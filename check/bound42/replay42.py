"""The formulas behind the bound 42: write them, compare hashes, solve them with CaDiCaL and replay the certificates.

usage: python3 replay42.py [-j WORKERS] [--hash] [--clauses FILE] [--every] [--again] WHAT ...

WHAT is any of
  first            the first family, 622 formulas (uz)
  43  44  45  46   the second family with this weight (term44), cut into pieces and parts
  47  25           one formula each: the weight 47, and the bound 25 (own)
  older            the eleven older formulas T24, S23_3 to S23_11 and Y0_12. They need Lean, see older/NOTICE
  43:17  first:1-5 single formulas or a range, by the number in pieces.tsv
  T24              one of the older formulas by its name
  cover            check that the pieces and parts cover all cases. Nothing is solved
  state            the same for the formulas that have been replayed so far, from the file replay42_done.tsv

--hash compares the hash of the uncut formula and of every formula "uncut formula and unit clauses". Nothing is solved.
--clauses FILE takes only the clauses of the uncut formula that FILE lists, and the unit clauses. If fewer clauses are
  refuted, the whole formula is too, so the list need not be trusted. core43.txt and core44.txt are for the weights 43 and 44,
  core43long.txt is a longer list for the weight 43. A satisfiable answer with a list says nothing. Then use a longer list
  or the whole formula.
--every also takes the rows of pieces.tsv that the cover does not need.
-j is the number of formulas at a time (default 1), --limit the seconds for one run of the solver (default: no limit).
Results go to replay42_done.tsv in the current folder. What is in it is skipped, so the same command goes on where it was
stopped. --again does not skip anything.

One uncut formula of the second family has 466 MB. The solver needs up to 5 GB of memory for it, and about 0.3 GB with a list.
A run takes from seconds to hours. All pieces together take hundreds of hours without a list.
"""
import argparse, base64, hashlib, itertools, json, lzma, pathlib, shutil, subprocess, sys, tempfile, threading
from concurrent.futures import ThreadPoolExecutor

here = pathlib.Path(__file__).resolve().parent
DONE = pathlib.Path("replay42_done.tsv")
lock = threading.Lock()


def table(name):
    head, *lines = [l.split("\t") for l in (here / name).read_text().splitlines()]
    return [dict(zip(head, l)) for l in lines]


UNCUT = {r["group"]: r for r in table("uncut.tsv")}
PIECES = table("pieces.tsv")


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while b := f.read(1 << 22):
            h.update(b)
    return h.hexdigest()


def build(program, d):
    """Compile into the directory d, so that nothing is written into this folder."""
    if program == "write11":
        if not (d / "older").exists():
            shutil.copytree(here / "older", d / "older", ignore=shutil.ignore_patterns(".lake"))
            subprocess.run(["lake", "build"], cwd=d / "older", check=True, stdout=subprocess.DEVNULL)
        return d / "older/.lake/build/bin/write11"
    subprocess.run(["c++", "-std=c++17", "-O2", "-w", here / f"{program}.cpp", "-o", d / program], check=True)
    return d / program


class Uncut:
    """One uncut formula, written once and compared with uncut.tsv."""

    def __init__(self, group, d, clauses=None):
        r = UNCUT[group]
        self.path = d / f"{group}.cnf"
        program = build(r["program"], d)
        subprocess.run([program, *[self.path if x == "OUT" else x for x in r["parameters"].split()]],
                       check=True, stdout=subprocess.DEVNULL)
        with open(self.path, "rb") as f:
            self.head = f.readline()
        self.variables, self.count = self.head.split()[2:]
        size = [self.variables.decode(), self.count.decode()]
        if size != [r["variables"], r["clauses"]] or sha(self.path) != r["sha256"]:
            sys.exit(f"the uncut formula {group} is not the one in uncut.tsv")
        print(f"{group}: the uncut formula has the hash of uncut.tsv", flush=True)
        self.count = int(self.count)
        self.names = {}  # diagram -> variable
        if pathlib.Path(f"{self.path}.map").exists():
            for l in open(f"{self.path}.map"):
                t = l.split()
                if t[0] == "occ" and (group != "first" or int(t[2]) < 20):
                    self.names["".join(t[3:])] = int(t[1])
        if clauses is not None:
            keep = set(clauses)
            with open(self.path, "rb") as f:
                f.readline()
                lines = [l for i, l in enumerate(f) if i in keep]
            assert len(lines) == len(keep)
            self.path.write_bytes(self.head + b"".join(lines))
            self.count = len(lines)

    def header(self, units):
        # without unit clauses the header stays as the program has written it
        return b"p cnf %s %d\n" % (self.variables, self.count + len(units)) if units else self.head

    def write(self, units, out):
        with open(self.path, "rb") as f, open(out, "wb") as o:
            f.readline()
            o.write(self.header(units))
            shutil.copyfileobj(f, o, 1 << 22)
            o.write(b"".join(b"%d 0\n" % x for x in units))

    def hashes(self, rows):
        """The hash of the whole formula for each row. The common part is read once for each number of unit clauses."""
        common = {}
        for r in rows:
            u = units_of(r)
            if len(u) not in common:
                h = hashlib.sha256(self.header(u))
                with open(self.path, "rb") as f:
                    f.readline()
                    while b := f.read(1 << 22):
                        h.update(b)
                common[len(u)] = h
            h = common[len(u)].copy()
            h.update(b"".join(b"%d 0\n" % x for x in u))
            yield r, h.hexdigest()


def units_of(r):
    return [int(x) for x in r["units"].split(",")] if r["units"] != "-" else []


def clause_list(name, group):
    """The numbers of the clauses, counted from 0 without the header. The file has a word, the weight, and base85 of xz of
    the gaps between the numbers, seven bits in a byte, the lowest first. A byte of 128 or more is not the last of its gap."""
    word, weight, *text = pathlib.Path(name).read_text().split()
    if word != "CORE42" or weight != group:
        sys.exit(f"{name} is a list for the weight {weight}, not for {group}")
    numbers, n, gap, shift = [], -1, 0, 0
    for b in lzma.decompress(base64.b85decode("".join(text))):
        gap |= (b & 127) << shift
        shift += 7
        if b < 128:
            n += gap
            numbers.append(n)
            gap = shift = 0
    return numbers


def check(r, uncut, d, limit):
    """Return a pair (good, text)."""
    with tempfile.TemporaryDirectory(dir=d) as t:
        cnf, lrat = pathlib.Path(t, "f.cnf"), pathlib.Path(t, "f.lrat")
        uncut.write(units_of(r), cnf)
        p = subprocess.run(["cadical", "--seed=0", "-q", "-n", *(["-t", str(limit)] if limit else []), "--lrat", "--no-binary",
                            cnf, lrat], capture_output=True, text=True)
        if p.returncode != 20:
            return False, {10: "satisfiable", 0: "no answer in the time limit"}.get(p.returncode, f"the solver returned {p.returncode}")
        cnf_sha = sha(cnf)
        p = subprocess.run([sys.executable, "-I", here.parent / "es7.py", "replay", cnf, lrat], capture_output=True, text=True)
        p = json.loads(p.stdout) if p.returncode == 0 else {}
        if p.get("unsat_verified") is not True or p.get("cnf_sha256") != cnf_sha:
            return False, "certificate rejected"
        return True, f"unsatisfiable, certificate accepted, {p['derived_clauses']} steps, solved formula {cnf_sha}"


def transposed(d):
    """The exchange of all signs exchanges the two coordinates of a diagram."""
    return "".join(str(sum(int(x) >= k for x in d)) for k in range(1, len(d) + 1))


def cover(group, rows, names):
    """Do the unit clauses of the rows cover every case? Return the number of cases that are covered and the number of all."""
    if group == "first":  # three unused names among 20, up to the exchange of all signs
        name = {v: k for k, v in names.items()}
        hit = set()
        for r in rows:
            u = units_of(r)
            assert sorted(map(abs, u)) == sorted(names.values())
            m = [name[-x] for x in u if x < 0]
            assert len(m) == 3
            hit |= {frozenset(m), frozenset(map(transposed, m))}
        return len(hit), sum(1 for _ in itertools.combinations(names, 3))
    small = sorted(d for d in names if d[0] != "4" and d[3] == "0")
    always = {names["0000"], names["1000"]}
    free = [names[d] for d in small if names[d] not in always]
    assert len(small) == 20 and len(free) == 18
    p = UNCUT[group]["parameters"].split()
    u0, u1 = (int(x) for x in p[p.index("U") + 1:p.index("U") + 3])
    bit = {v: 1 << i for i, v in enumerate(free)}
    seen = bytearray(1 << 18)  # one place for each set of used names
    for r in rows:
        u = units_of(r)
        base = sum(bit[x] for x in u if x > 0 and x not in always)
        assert all(x in always or abs(x) in bit for x in u)
        sums = [base]
        for v in bit.keys() - set(map(abs, u)):
            sums += [s | bit[v] for s in sums]
        for s in sums:
            seen[s] = 1
    cases = [s for s in range(1 << 18) if u0 <= bin(s).count("1") + 2 <= u1]
    return sum(seen[s] for s in cases), len(cases)


def select(what, every):
    """The rows for the words on the command line, by group, each row once."""
    jobs = {}
    for w in what:
        g, _, part = w.partition(":")
        if g == "older" or g in UNCUT and UNCUT[g]["program"] == "write11":
            groups = [k for k in UNCUT if UNCUT[k]["program"] == "write11"] if g == "older" else [g]
            new = [dict(group=k, number="1", units="-", sha256=UNCUT[k]["sha256"]) for k in groups]
        else:
            a, _, b = part.partition("-")
            if part and not (a.isdigit() and (b or a).isdigit()):
                sys.exit(f"what is {w}? See --help")
            new = [r for r in PIECES if r["group"] == g and (int(a) <= int(r["number"]) <= int(b or a) if part
                                                             else every or r["cover"] == "yes")]
        if not new:
            sys.exit(f"nothing is called {w}, see --help")
        for r in new:
            old = jobs.setdefault(r["group"], [])
            if r not in old:
                old.append(r)
    return jobs


def finished(kinds):
    lines = [l.split("\t") for l in DONE.read_text().splitlines()] if DONE.exists() else []
    return {tuple(l[1:4]) for l in lines if len(l) == 5 and l[0] in kinds}


def report(name, good, text, kind, r):
    with lock:
        print(f"{name}: {'' if good else 'NOT REFUTED, '}{text}", flush=True)
        if good:
            with open(DONE, "a") as o:
                o.write("\t".join([kind, r["group"], r["number"], r["sha256"], text]) + "\n")


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("-j", type=int, default=1)
    a.add_argument("--limit", type=int, default=0)
    a.add_argument("--clauses")
    for x in ("hash", "every", "again"):
        a.add_argument("--" + x, action="store_true")
    a.add_argument("what", nargs="+")
    a = a.parse_args()
    bad = total = 0
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d)
        for w in {"cover", "state"} & set(a.what):
            a.what = [x for x in a.what if x != w]
            done = finished(["replay"])
            for g in ("first", "43", "44", "45", "46"):
                rows = [r for r in PIECES if r["group"] == g]
                rows = [r for r in rows if r["cover"] == "yes"] if w == "cover" else \
                       [r for r in rows if (r["group"], r["number"], r["sha256"]) in done]
                u = Uncut(g, d)
                hit, cases = cover(g, rows, u.names)
                u.path.unlink()
                total += 1
                bad += hit < cases
                print(f"{g}: {len(rows)} {'formulas' if w == 'cover' else 'replayed formulas'} cover {hit} of {cases} cases", flush=True)
            if w == "state":
                for g in [k for k in UNCUT if k not in ("first", "43", "44", "45", "46")]:
                    total += 1
                    replayed = (g, "1", UNCUT[g]["sha256"]) in done
                    bad += not replayed
                    print(f"{g}: {'replayed' if replayed else 'open'}")
        for g, rows in select(a.what, a.every).items():
            if not a.again:
                done = finished(["hash" if a.hash else "replay"])  # a replay does not compare the whole formula
                left = [r for r in rows if (g, r["number"], r["sha256"]) not in done]
                if len(left) < len(rows):
                    print(f"{g}: {len(rows) - len(left)} of {len(rows)} are in {DONE} and are skipped")
                if not left:
                    continue
                rows = left
            total += len(rows)
            u = Uncut(g, d, clause_list(a.clauses, g) if a.clauses and not a.hash else None)
            if a.hash:
                for r, h in u.hashes(rows):
                    good = h == r["sha256"]
                    bad += not good
                    if good:
                        with open(DONE, "a") as o:
                            o.write("\t".join(["hash", g, r["number"], h, "equal hash"]) + "\n")
                    else:
                        print(f"{g}:{r['number']}: the hash differs from pieces.tsv")
                print(f"{g}: {len(rows)} hashes compared", flush=True)
            else:
                def one(r):
                    good, text = check(r, u, d, a.limit)
                    report(f"{g}:{r['number']}", good, text + (f", clause list {pathlib.Path(a.clauses).name}" if a.clauses else ""), "replay", r)
                    return good
                with ThreadPoolExecutor(a.j) as pool:
                    bad += list(pool.map(one, rows)).count(False)
            u.path.unlink()
    print(f"{total - bad} of {total} checks are good.")
    sys.exit(bad > 0)

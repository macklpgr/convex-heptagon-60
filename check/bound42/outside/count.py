"""What the replays in outside.tsv cover.   usage: python3 count.py [--list] [--sets]     (standard library, some seconds)

A formula of the second family says of each of 18 names (diagrams) that it is unused, or used, or it says nothing (open).
The bound needs a refutation for EVERY set of unused names: 4 or more names in the group 43 (261,156 sets), exactly 3, 2, 1 in
the groups 44, 45, 46. This script takes these sets one by one. The number of a position is not evidence for anything.

A row covers the sets in which all names of `missing` are unused, the names of `open` are used or not, and all others are used,
and in which also `part` holds: +2210 = used, -2210 = unused. Conditions in `part` on anything else (C>=5, A<7, +3111) count
only if all their combinations have been refuted, by rows with the same author, position and open names.
Rows with the cut `unknown` cover nothing. Rows with the evidence `statement` are left out first and then counted separately.

--list prints the pieces with a hole, --sets prints every uncovered set. The exit status is 0 if nothing is uncovered.
"""
import collections, csv, itertools, pathlib, random, re, sys

here = pathlib.Path(__file__).resolve().parent
ROWS = list(csv.DictReader(open(here / "outside.tsv"), delimiter="\t"))
PIECES = list(csv.DictReader(open(here.parent / "pieces.tsv"), delimiter="\t"))

# the 18 names and the list of positions, from the rule
L = sorted((f"{a}{b}{c}0" for a in range(4) for b in range(a + 1) for c in range(b + 1)), key=lambda s: (sum(map(int, s)), s))[2:]
BIT = {name: 1 << i for i, name in enumerate(L)}
LIST = [(str(w), m) for w in (43, 44, 45) for m in itertools.combinations(L, 47 - w)]
random.Random(20261225).shuffle(LIST)
LIST += [("46", (name,)) for name in L]
SIZE = [bin(s).count("1") for s in range(1 << 18)]
NEEDED = {g: [s for s in range(1 << 18) if (SIZE[s] >= 4 if g == "43" else SIZE[s] == 47 - int(g))] for g in ("43", "44", "45", "46")}
assert len(L) == 18 and collections.Counter(g for g, _ in LIST) == {"43": 3060, "44": 816, "45": 153, "46": 18}
assert len(NEEDED["43"]) == 261156


def names(text):
    return [] if text in ("-", "?") else text.split(",")


def open_in(p, cut):
    """The names that the piece at the position p leaves open: below the four named ones, or above them."""
    g, m = LIST[p]
    i = [L.index(x) for x in m]
    return [] if g != "43" else L[:min(i)] if cut == "largest" else L[max(i) + 1:]


def sets(missing, open_):
    """All sets of unused names that contain `missing` and beyond it only names from `open_`, as numbers."""
    s = [sum(BIT[x] for x in missing)]
    for x in open_:
        s += [y | BIT[x] for y in s]
    return s


KNOWN = {(r["group"], r["sha256"]): r["units"] for r in PIECES}
EXTRA = {("1250", "whole", "83f3815dc7b013c312545b03641536de5665a7cbfc55c1e6e4a79f7ad4c1e7f9")}  # refuted whole, pieces.tsv has it only in parts; the formula was written again and has this hash
if not {r["cut"] for r in ROWS} <= {"largest", "smallest", "all fixed", "unknown"}:
    sys.exit("outside.tsv: a cut that this program does not know")
FIRST = [sets(LIST[p][1], open_in(p, "largest")) for p in range(len(LIST))]  # the pieces of the first run
assert sorted(s for p, f in enumerate(FIRST) if LIST[p][0] == "43" for s in f) == NEEDED["43"]


def split(part):
    """The conditions of a part: a dictionary from a name or another condition to yes or no."""
    out = {}
    for x in [] if part == "whole" else part.split():
        t = re.fullmatch(r"([+-])(\d{4})|([AC])(>=|<)(\d+)", x)
        if not t:
            sys.exit(f"outside.tsv: what is the part {part!r}?")
        k, v = (t[2], t[1] == "+") if t[2] else (t[3] + t[5], t[4] == ">=")
        assert k not in out
        out[k] = v
    return out


def usable(r):
    """A row `same formula` counts only if its hash is in pieces.tsv or in EXTRA."""
    return r["encoding"] != "same formula" or (r["group"], r["sha256"]) in KNOWN or (r["position"], r["part"], r["sha256"]) in EXTRA


def block45(rows):
    """The 153 rows of the group 45 by Mack Grenfell refute one statement together. If one is missing or not whole, none of them counts."""
    b = [r for r in rows if r["group"] == "45" and r["author"] == "Mack Grenfell" and r["encoding"] == "own encoding"]
    good = {r["position"] for r in b if r["part"] == "whole" and r["cut"] == "all fixed" and r["evidence"] == "table"}
    return rows if len(good) == len(b) == 153 else [r for r in rows if r not in b]


def covered(rows):
    """The sets that these rows of ONE author, position and choice of open names refute, all of their conditions considered."""
    if rows[0]["cut"] == "unknown":
        return set()
    rows = [r for r in rows if (r["evidence"] == "table" or r["part"] == "whole") and usable(r)]
    if not rows:
        return set()
    missing, open_ = names(rows[0]["missing"]), names(rows[0]["open"])
    if any(r["evidence"] == "statement" for r in rows):
        return set(sets(missing, open_))
    fixed = {x: x not in missing for x in BIT if x not in open_}  # +x for a used name says nothing new, -x leaves no set at all
    parts = [{k: v for k, v in split(r["part"]).items() if k not in fixed} for r in rows
             if all(fixed.get(k, v) == v for k, v in split(r["part"]).items())]
    other = sorted({k for c in parts for k in c if k not in BIT})
    result = None
    for v in itertools.product((True, False), repeat=len(other)):
        case, hit = dict(zip(other, v)), set()
        for c in parts:
            if all(case[k] == c[k] for k in c if k in case):
                hit.update(sets(missing + [k for k in c if k in BIT and not c[k]], [k for k in open_ if k not in c]))
        result = hit if result is None else result & hit
    return result


def count(rows):
    """Cover of each group of rows, and for the tables alone and with the statements: how often each set is covered."""
    rows = block45(rows)
    groups = collections.defaultdict(list)
    for r in rows:
        groups[int(r["position"]), r["author"], r["open"], r["evidence"]].append(r)
    cover = {k: covered(v) for k, v in groups.items()}
    # Parts of one position by several authors, same open names, tables only: together they can cover sets that no single author covers.
    joint = collections.defaultdict(list)
    for (p, a, o, e), v in groups.items():
        if e == "table" and o != "?":
            joint[p, o].append((a, v))
    for (p, o), v in joint.items():
        if len(v) > 1:
            new = covered([r for _, x in v for r in x]) - set().union(*(cover[p, a, o, "table"] for a, _ in v))
            if new:
                cover[p, "several authors together", o, "table"] = new.union(*(cover[p, a, o, "table"] for a, _ in v))
    times, out = {g: [0] * (1 << 18) for g in NEEDED}, {}
    for kind in ("table", "statement"):
        for (p, a, _, e), s in cover.items():
            if e == kind:
                t = times[LIST[p][0]]
                for x in s:
                    t[x] += a != "several authors together" or not t[x]
        out[kind] = {g: bytes(map(bool, t)) for g, t in times.items()}
    return cover, times, out


def holes(hit):
    """The pieces of the first run with at least one uncovered set."""
    return [p for p, f in enumerate(FIRST) if not all(map(hit[LIST[p][0]].__getitem__, f))]


# 1. the rows fit the list, `cut` fits `open`, and the common formulas have the hashes and unit clauses of pieces.tsv
variable = {}
for r in PIECES:
    if r["group"] == "46":
        variable[-min(map(int, r["units"].split(",")))] = r["unused"]
seen, unknown = set(), []
for r in ROWS:
    p = int(r["position"])
    if (r["group"], tuple(names(r["missing"]))) != LIST[p]:
        sys.exit(f"position {p} does not fit the list")
    right = {"all fixed": r["open"] == "-", "unknown": r["open"] == "?"}.get(r["cut"])
    if right is None:
        right = r["open"] != "-" and names(r["open"]) == open_in(p, r["cut"])
    if not right:
        sys.exit(f"position {p}: the column `cut` does not fit the column `open`")
    k = (p, r["author"], r["part"], r["cut"], r["sha256"])
    assert k not in seen
    seen.add(k)
    if r["encoding"] == "same formula" and (r["group"], r["sha256"]) not in KNOWN:
        if usable(r):
            unknown.append(p)  # a piece refuted whole that pieces.tsv has only in parts
        else:
            print(f"position {p}: a hash that is not in pieces.tsv, the row counts for nothing")
    elif r["encoding"] == "same formula":
        u = [int(x) for x in KNOWN[r["group"], r["sha256"]].split(",")]
        c = split(r["part"])
        assert {variable[-x] for x in u if x < 0} == set(names(r["missing"])) | {k for k in c if not c[k]}
        assert set(L) - {variable.get(abs(x)) for x in u} == set(names(r["open"])) - set(c)
print(f"{len(ROWS)} rows, {sum(r['encoding'] == 'same formula' for r in ROWS) - len(unknown)} of them with the hash and the unit clauses of pieces.tsv")
print(f"whole pieces that pieces.tsv has only in parts, hash not compared here: {' '.join(map(str, unknown)) or 'none'}")
print(f"rows whose cut is unknown, they count for nothing: {sum(r['cut'] == 'unknown' for r in ROWS)}\n")

# 2. the sets
COVER, TIMES, HIT = count(ROWS)
print("group   sets of unused names   covered by tables   and statements   uncovered")
for g in NEEDED:
    a, b = (sum(map(HIT[k][g].__getitem__, NEEDED[g])) for k in ("table", "statement"))
    print(f"{g:>5}   {len(NEEDED[g]):>20}   {a:>17}   {b:>14}   {len(NEEDED[g]) - b:>9}")
hit = HIT["statement"]
openp = holes(hit)
print(f"\nPieces of the first run (cut `largest`) without a hole: {4029 - sum(p < 4029 for p in openp)} of 4029 in the groups 43 to 45, "
      f"{18 - sum(p >= 4029 for p in openp)} of 18 in the group 46")
only = sorted(set(holes(HIT["table"])) - set(openp))
print(f"of these only with rows of the kind `statement`: {len(only)}: {' '.join(map(str, only)) or 'none'}")

# 3. positions closed in one single cut. This number alone proves nothing for the group 43
full = collections.defaultdict(dict)  # position -> author -> the choices of open names in which this author refuted it completely
for (p, a, o, e), s in COVER.items():
    if o != "?" and s >= set(sets(LIST[p][1], names(o))):
        full[p].setdefault(a, set()).add(o)
ways = {p: {o for x in full[p].values() for o in x} for p in full}
text = {c: [",".join(open_in(p, c)) or "-" for p in range(len(LIST))] for c in ("largest", "smallest")}
single = {c: {p for p in ways if LIST[p][0] == "43" and text[c][p] in ways[p]} for c in text}
never = [p for p in range(4029) if p not in full]
print(f"\nPositions closed in one single cut, group 43: {len(single['largest'])} in `largest`, {len(single['smallest'])} in `smallest`, "
      f"{len(single['largest'] | single['smallest'])} in one or the other, of 3060")
print(f"Positions of the groups 43 to 45 closed in one or the other: {4029 - len(never)}, in neither: {len(never)}: {' '.join(map(str, never))}")
print(f"Closed only in the other cut, so that the piece of the first run still has a hole: {len(set(openp) - set(never))}")

# 4. authors and encodings
print("\nauthor                    positions   43 (largest / smallest)     44    45   46   formulas            steps   without hash")
for a in sorted({r["author"] for r in ROWS}):
    mine = [r for r in ROWS if r["author"] == a]
    ps = [p for p in full if a in full[p]]
    c = collections.Counter(LIST[p][0] for p in ps)
    b, t = (sum(LIST[p][0] == "43" and text[d][p] in full[p][a] for p in ps) for d in text)
    print(f"{a:<25} {len(ps):>9}   {c['43']:>4} ({b:>4} / {t:>4})         {c['44']:>5} {c['45']:>5} {c['46']:>4}   {len(mine):>8}   "
          f"{sum(int(r['steps'] or 0) for r in mine):>14,}   {sum(not r['sha256'] for r in mine)}")
print(f"{'all':<25} {len(full):>9} {'':>40}   {len(ROWS):>8}   {sum(int(r['steps'] or 0) for r in ROWS):>14,}")
several = [p for p in full if len(full[p]) > 1]
same = [p for p in several if max(collections.Counter(o for x in full[p].values() for o in x).values()) > 1]
print(f"\npositions closed by two or more authors: {len(several)}, among them {len(same)} where two authors leave the same names open")
print("\nencoding                  formulas   share")
for e in ("same formula", "subset of its clauses", "own encoding"):
    n = sum(r["encoding"] == e for r in ROWS)
    if e == "own encoding":
        borrowed = sum(r["encoding"] == e and r["group"] == "43" and r["author"] == "Mack Grenfell" for r in ROWS)
    print(f"{e:<25} {n:>8}   {n / len(ROWS):>5.1%}")
if borrowed:
    print(f"  of these {borrowed} are runs of James Robert Brisbourne's programs by Mack Grenfell: Brisbourne's encoding, not one more")

# 5. three controls: the count has to notice one missing row, one row with the wrong cut, and a gap in the joint rows of the group 45
size = {p: sum(1 for r in ROWS if int(r["position"]) == p) for p in {int(r["position"]) for r in ROWS}}


def control(what, change, fit):
    for i, r in enumerate(ROWS):
        p = int(r["position"])
        if r["group"] == "43" and r["part"] == "whole" and r["cut"] == "largest" and size[p] == 1 and p not in openp and fit(p):
            new = holes(count(ROWS[:i] + change(r) + ROWS[i + 1:])[2]["statement"])
            print(f"control, {what} (position {p}): {len(new) - len(openp)} more piece(s) with a hole, this one {'noticed' if p in new else 'NOT NOTICED'}")
            return p in new and set(openp) <= set(new)
    print(f"control, {what}: no suitable row")
    return False


print()
good = control("one row removed", lambda r: [], lambda p: True)
good &= control("the cut of one row swapped", lambda r: [dict(r, cut="smallest", open=text["smallest"][int(r["position"])])],
                lambda p: text["smallest"][p] != "-" and any(TIMES["43"][s] == 1 and SIZE[s] > 4 for s in FIRST[p]))
i45 = next(i for i, r in enumerate(ROWS) if r["group"] == "45" and r["author"] == "Mack Grenfell")
new = holes(count(ROWS[:i45] + ROWS[i45 + 1:])[2]["statement"])
print(f"control, one of the 153 joint rows of the group 45 removed: {len(new) - len(openp)} more piece(s) with a hole, {'noticed' if len(new) > len(openp) + 100 else 'NOT NOTICED'}")
good &= len(new) > len(openp) + 100
if "--list" in sys.argv:
    print(f"\npieces of the first run with a hole, {len(openp)}:\n{' '.join(map(str, openp))}")
if "--sets" in sys.argv:
    print("\nuncovered sets of unused names:")
    for g in NEEDED:
        for s in NEEDED[g]:
            if not hit[g][s]:
                print(g, ",".join(x for x in L if s & BIT[x]))
sys.exit(not good or bool(openp))

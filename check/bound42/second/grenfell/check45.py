"""The 153 formulas for the weight 45 with 27 points.

usage: python3 check45.py                    write all formulas and compare the hashes with ../../outside/outside.tsv
       python3 check45.py 3320,3330 ...      also solve these formulas with CaDiCaL and replay the certificates with es7.py

The names are the two unused diagrams, as in the column `missing` of outside.tsv.
"""
import csv, hashlib, json, pathlib, subprocess, sys, tempfile

here = pathlib.Path(__file__).resolve().parent
ROWS = {r["missing"]: r for r in csv.DictReader(open(here.parents[1] / "outside/outside.tsv"), delimiter="\t")
        if r["group"] == "45" and r["author"] == "Mack Grenfell"}
transposed = lambda d: "".join(str(sum(int(x) >= k for x in d)) for k in range(1, 5))
bad = 0
with tempfile.TemporaryDirectory() as d:
    d = pathlib.Path(d)
    subprocess.run(["c++", "-std=c++17", "-O2", "-w", here / "weight.cpp", "-o", d / "weight"], check=True)
    for names in sys.argv[1:] or ROWS:
        r, f = ROWS[names], d / "f.cnf"
        subprocess.run([d / "weight", f, "27", ",".join(map(transposed, names.split(","))), "3"], check=True, stderr=subprocess.DEVNULL)
        good = same = hashlib.sha256(f.read_bytes()).hexdigest() == r["sha256"]
        text = ""
        if sys.argv[1:]:
            p = subprocess.run(["cadical", "-q", "-n", "--seed=0", "--lrat", "--no-binary", f, d / "f.lrat"])
            q = subprocess.run([sys.executable, "-I", here.parents[2] / "es7.py", "replay", f, d / "f.lrat"], capture_output=True, text=True)
            q = json.loads(q.stdout) if q.returncode == 0 else {}
            proved = p.returncode == 20 and q.get("unsat_verified") is True and q.get("cnf_sha256") == r["sha256"]
            good, text = good and proved, ", unsatisfiable, certificate accepted" if proved else ", NOT REFUTED"
        bad += not good
        print(f"{names}: {'equal hash' if same else 'THE HASH DIFFERS'}{text}", flush=True)
print(f"{len(sys.argv[1:] or ROWS) - bad} of {len(sys.argv[1:] or ROWS)} are good.")
sys.exit(bad > 0)

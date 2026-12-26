Second encoding of the pieces of weight 43 to 46 for the bound 42, and b18.cpp for 54 of the pairs of lists of b + 18.
Written by Claude Opus 5.6 for James Robert Brisbourne. No person has checked these programs.

w46.cpp   writes a formula: w46 OUT MISSING W 23 25 0 ULO UHI. MISSING "-" gives the uncut formula of a weight (and OUT.map, the variables).
w43.cpp   the older version, used for the first positions of the ledger that are marked "whole".
units.py  the unit clauses of one piece: units.py OUT.map MISSING 0   (1 instead of 0 for weights 45, 46)
lazy.cpp  starts with a small set of clauses, solves, adds clauses of the full formula that the solution breaks, repeats.
close.sh  writes the small formula, solves it with a proof, replays the proof with es7.py. used.cpp finds the clauses that the proof needs.
fin.sh, direct.sh  run many pieces and pass the needed clauses on to the next piece.
sample.py the first 600 positions of the shuffled list for the weights 43 to 45. The weight 46 has numbers of its own.

Build: g++ -O2 -std=c++17 for w43, w46, b18, used; lazy needs CaDiCaL: g++ -O2 -std=c++17 -I CADICAL/src lazy.cpp CADICAL/build/libcadical.a -o lazy
Example (weight 44). The scripts need bash, timeout, tac, flock and Python with NumPy. For them the variable CADICAL is the path of the
solver program, and ES7 the path of es7.py. In the line for g++ above, CADICAL is the source folder of the solver.
  ./w46 b44.cnf - 44 23 25 0 17 17
  mkdir -p claim; echo 1 > pool44
  echo "test $(python3 units.py b44.cnf.map 2100,3100,3330 0)" > list
  CAP=2000 ./lazy b44.cnf pool44 L 900 < list ; cat closed.txt
Uncut formulas, SHA-256: weight 43 (./w46 b43.cnf - 43 23 25 0 0 16) 2b6d5be3372b66bcc353dec44a8832e7c4c4c9975584246472c8c266e920c2fa
                         weight 44 6e8117c241eb62a11de7887e57259ed4926c60baa51d86d47fa7d5ede64dc8ea

# The bound 42

> Every signed order without a six-cup has at most 42 points.

This is Section "The bound 42 for signed orders without six-cups" of the paper *Every 60 points contain a convex heptagon*. **No person has checked it.** The bound rests on 4,682 formulas:

| group | formulas | program | used for |
|---|---|---|---|
| `first` | 622 | [uz.cpp](uz.cpp) | no 17 points that end no five-chain together with 17 others that begin none |
| `43`, `44`, `45`, `46` | 3,060 + 816 + 153 + 18 | [term44.cpp](term44.cpp) | the weight of one side, for at most 16 and for 17, 18, 19 small points |
| `47` | 1 | [term44.cpp](term44.cpp) | the same for 20 small points |
| `25` | 1 | [own.cpp](own.cpp) | at most 25 points without a five-cup |
| `T24` | 1 | [older](older) | at most 23 points in one of the two sides |
| `S23_3` to `S23_11`, `Y0_12` | 10 | [older](older) | at most 22 points in the other one |

The comment at the top of each program says how to call it. The clause groups (T1) to (T9) and (U1) to (U5) of the paper are marked in the source. The eleven older formulas are by Ali Uyar and Carlos Rey González, see [NOTICE](older/NOTICE).

## Uncut formulas and pieces

[uncut.tsv](uncut.tsv) has the parameters, the size and the SHA-256 of the uncut formulas. The first five groups are not refuted whole. Each of their formulas is an uncut formula together with unit clauses that say which diagrams are used and which are not. Of the 3,060 pieces of weight 43, 136 are cut further, into 934 parts. So a full replay of the five groups has 5,467 formulas. (The paper counts 129 such pieces. Seven of the 136 were also refuted whole, and here their parts are used.)

[pieces.tsv](pieces.tsv) has one line for each formula that was refuted:

| column | meaning |
|---|---|
| group, number | the name of the formula in this folder |
| unused | the diagrams that the unit clauses exclude. For a piece of the paper they are its name |
| cover | `yes` for a set of formulas that covers all cases. The lines with `no` were refuted too, but they are not needed |
| units | the unit clauses |
| sha256 | the hash of the whole formula: all clauses of the uncut formula, then the unit clauses in this order |
| solved | the first 8 digits of the hash of the formula that was solved in the first run. It often had fewer clauses |
| steps | the number of steps of the certificate in the first run |

The first run was done by AI systems of Wilhelm Klopp. The columns `solved` and `steps` are the record of it.

## Fewer clauses

If a part of the clauses is refuted, the whole formula is refuted too. [core43.txt](core43.txt) and [core44.txt](core44.txt) list 600,605 of the 12.6 million clauses. They are the same list for the two weights. Most pieces are refuted with them in seconds to minutes. [core43long.txt](core43long.txt) lists 1,708,100 clauses of the formula for weight 43, for pieces for which the short list is not enough. The lists need not be trusted.

## Check it yourself

You need Python 3.9 or later, a C++17 compiler and [CaDiCaL](https://github.com/arminbiere/cadical) 3.1.1. For the eleven older formulas you also need [Lean](https://github.com/leanprover/elan) 4.37.1, without Mathlib.

```sh
python3 replay42.py cover                          # the pieces and parts cover all cases, no solving
python3 replay42.py --hash --every first 43 44 45 46 47 25   # writes all formulas of the ledger and compares the hashes, no solving
python3 replay42.py 25 47 first:1-5                # single formulas
python3 replay42.py -j 4 --clauses core44.txt 44   # the weight 44 with the short list
python3 replay42.py state                          # what the replays so far cover
```

For each formula the script writes the file, solves it, and replays the certificate with [es7.py](../es7.py). It goes on where it was stopped. With `--clauses` it does not write the whole formula, so only `--hash` compares that hash.

## What this does not show

- **That the clauses are true.** This is an argument in the paper. It has also been carried out in Lean, see [lean](../../lean/README.md).
- **That the first run took place as recorded.** The certificates are not in this folder. The later runs by other authors are in [outside](outside/README.md).

# 60 points force a convex heptagon

**No person has checked the proof, and it has not been peer reviewed.** AI systems found it, wrote it and checked it. If you find a mistake, please open an issue.

> **Theorem.** Every set of 60 points in the plane, no three on a line, contains the vertices of a convex heptagon.

The conjectured answer is 33. This improves the bound of [63](https://github.com/macklpgr/convex-heptagon-63).

The written proof is in the paper *Every 60 points contain a convex heptagon*: [hexagon:2612.08767](https://hexagonmath.org/2612.08767), [PDF](paper/main.pdf), [source](paper/main.tex). It has two parts. If every signed order without six-cups has at most b points, and b is at least 28, then every b + 18 points contain a convex heptagon. And b = 42 has this property. This folder has the programs that write the formulas for both parts, and scripts that check them.

## What to trust

The theorem rests on

- the written proof in the paper. No program checks it as a whole.
- the theorem on families of six-cups from the paper for [66](https://github.com/macklpgr/convex-heptagon-66), which uses 168 formulas. They are not in this folder and were not run for it.
- the 197 formulas in [check](check), and the argument in the paper, section "The formulas", that a counterexample would give a solution of one of the formulas for its case. The proof uses 196 of them. Formula 4 is kept so that the numbers are those of the paper.
- the 4,682 formulas for the bound 42 in [check/bound42](check/bound42). Eleven of them are older: T24 of [Ali Uyar](https://github.com/aliuyar1234/verified-math-bounds) and the ten formulas that [Carlos Rey González](https://github.com/3A-MES/convex-heptagon-69) uses for the bound 22. See [NOTICE](check/bound42/older/NOTICE).
- the replay program [es7.py](check/es7.py). The solver does not have to be trusted.

With the older bound b = 44 from the folder for [65](https://github.com/macklpgr/convex-heptagon-65), the first part alone gives 62 points.

## What is here

| formulas | program | what they exclude |
|---|---|---|
| 1 to 3 | [sides](check/sides.cpp) | seven paths on the two sides of an upper point, as 6+1, 5+2 and 4+3 |
| 4 | [last_pairs](check/last_pairs.cpp) | eleven disjoint last pairs of six-cups before a cap of three points. Not used |
| 5, 6 | [cycle](check/cycle.cpp), [cycle30](check/cycle30.cpp) | three paths before and two paths after a six-cup |
| 7 | [obstruct](check/obstruct.cpp) | six paths before a six-cup that a negative triple obstructs |
| 8 to 12 | [closed](check/closed.cpp), [closed_extra](check/closed_extra.cpp) | six paths strictly on the two sides of a point, and one more that starts there |
| 13 | [removable](check/removable.cpp) | seven paths below a chord whose two ends are both not removable |
| 14 | [one_side](check/one_side.py) | seven paths before a cap of three points |
| 15 to 107 | [five](check/five.cpp), [five_basis](check/five_basis.cpp), [five_overlap](check/five_overlap.cpp), [five_touch](check/five_touch.cpp), [five_apart](check/five_apart.cpp), [five_six](check/five_six.cpp) | five payments with one of 63 pairs of lists of labels, after which six paths are left |
| 108 to 111 | [corners_tail](check/corners_tail.cpp), [corners](check/corners.cpp) | three views at once, in the four cases that are left at the end |
| 112 to 197 | [moved](check/moved.cpp), [moved_split](check/moved_split.cpp) | four payments and six paths, in the order in which one point has been moved, for 78 pairs of lists |

The comment at the top of each program says how to call it and where the paper explains the clauses. The files `r1.hpp` to `r19.hpp` write the further clauses (R1) to (R21) for six pairs of lists.

- [ledger.tsv](check/ledger.tsv) has the parameters, the size and the SHA-256 of each formula, and the number of steps of its shortened certificate. The numbers are those of the paper.
- [controls.tsv](check/controls.tsv) has the parameters, the size and the SHA-256 of three formulas that must be satisfiable: formula 4 with ten pairs, and formulas 5 and 6 with one path less on the right.
- [assignment.md](check/assignment.md) says what the variables mean and which function writes which clauses.
- [replay.py](check/replay.py) does the checks for the 197 formulas.
- [bound42](check/bound42) has the programs, the ledger and the script for the bound 42.
- [bound42/outside](check/bound42/outside) lists the runs for the bound 42 by other authors, and [bound42/second](check/bound42/second) has programs of theirs.
- [lean](lean) has the Lean files that deduce the bound 42 from its formulas.

Formulas 1 to 13 and 108 to 111 are formulas of the paper for 63, and formula 14 is one of the paper for 65. The files are the same.

## Check it yourself

You need Python 3.9 or later, a C++17 compiler and [CaDiCaL](https://github.com/arminbiere/cadical) 3.1.1.

```sh
python3 check/replay.py                 # the 197 formulas, takes many hours
python3 check/replay.py --hash          # only writes them and compares the hashes, no solving
python3 check/replay.py 4 47-50 moved   # single formulas, a range, or all formulas of one program
python3 check/replay.py controls        # the three satisfiable formulas
python3 check/replay.py damaged         # damaged certificates must be rejected
python3 check/replay.py -j 3 all        # everything, three at a time
```

For each formula the script writes the file, compares its size and SHA-256 with the ledger, solves it, and replays the certificate with `es7.py`. For a satisfiable control it tests the model against every clause. All large files are temporary and are deleted. The script notes what is done, and the same command goes on where it was stopped.

For the bound 42 see [check/bound42](check/bound42/README.md).

## What was run

With the programs of this folder, on one laptop, with CaDiCaL 3.1.1, in December 2026:

| what | result |
|---|---|
| the 197 formulas: written | all sizes and hashes are those of the ledger |
| the 197 formulas: solved and replayed | **44 of the 197** from this folder so far, all unsatisfiable, and `es7.py` accepted the certificates. For the complete runs with the same hashes see below |
| the three controls | satisfiable, and each model satisfies every clause |
| damaged certificates of formula 4 | five of five rejected |
| the bound 42: written | the hashes of all 18 uncut formulas are those of [uncut.tsv](check/bound42/uncut.tsv) |
| the bound 42: the pieces | the pieces and parts cover all cases. The 5,854 whole formulas in the ledger were written, and all have the SHA-256 of the ledger |
| the bound 42: solved and replayed | **only seven formulas**: `first:1`, `43:1`, `44:1`, `44:2`, `25`, `S23_3`, `Y0_12`, those of the weights 43 and 44 with the short lists of clauses. Unsatisfiable, certificates accepted |

Before this folder was made, all 197 formulas were solved and replayed twice, by AI systems of Mack Grenfell and of Wilhelm Klopp, with the same hashes. Those runs used the same programs under older names.

AI systems of Wilhelm Klopp refuted the formulas of both families and the formula for the bound 25 and replayed the certificates, some pieces in several parts. After that, AI systems of five other authors made runs of their own. Together these cover all cases of the 4,047 pieces of the weights 43 to 46. No single author covered all of them. The first family, the weight 47 and the bound 25 were also done again. The tables are in [check/bound42/outside](check/bound42/outside/README.md).

## What this does not show

- **That the clauses are true.** The programs show that the files are unsatisfiable. That a counterexample would satisfy every clause is an argument on paper. For the bound 42 it has also been carried out in Lean, see the paper.
- **That the runs took place.** No certificate is stored here. The tables are records of the runs.
- **The rest of the proof.** The way from the formulas to 60 is a long written argument, and at several places its count has no slack. An error of 1 in one of the older inputs or in the bound 42 would break it.
- **The older inputs.** The 168 formulas were not checked again here.
- **Independence.** Nearly all runs use the same solver, and most of them the same replay program. The situations of the 197 formulas were also encoded a second time by other systems, from a description in words. For the bound 42 this has been done for a part of the pieces only. The paper says by whom. Some of these programs are in [check/bound42/second](check/bound42/second), the others are not in this folder.

## Contributions

The mathematics and the text were produced by AI systems run by the authors. AI systems found the proof and carried out the readings, encodings and replays. No person has checked the proof, and the paper has not been peer reviewed. The list is the one of the paper, which also gives the numbers of positions.

- *Mack Grenfell*: GPT-6 Codex, with critiques and ideas from Claude Fable and Gemini 4 Neon, found the proof of ES(7) ≤ b + 18 and produced the 197 formulas and the programs used here. The formulas 1 to 13 and 108 to 111 are from the paper for 63, and formula 14 is from the one for 65. Claude Opus 5.6 wrote the text of the paper and derived the steps again. Checks of the cover and of the files for the bound 42, another encoding of weight 45, the runs for 56 pieces of the first family, and runs for the weights 43 and 44, some of them with the programs of James Robert Brisbourne.
- *Wilhelm Klopp* (Claude Opus 5.6 and other systems): the bound 42, with its two families of formulas, the formula for 25, the cut into pieces, the runs and their replay, the Lean proof that reduces the bound to the formulas, and the first version of that section. Readings of the proof of b + 18, the replay of all 197 formulas with their own solver runs, and independent encodings of the formulas 1 to 3 and 14 and of all 141 pairs of lists. For their encoding of the formulas 1 to 3 they proved the reduction in Lean.
- *James Robert Brisbourne* (Claude Opus 5.6): independent encodings of the formulas 1 to 13, a second encoding of the 18 pieces of weight 46 and of pieces of the weights 43, 44 and 45 for the bound 42, an encoding for 54 of the pairs of lists of labels in the formulas 15 to 107 and 112 to 197, and a reading of the proof of the bound 42 from its two propositions.
- *Dave Askey* (GPT-6 Codex and Claude Fable): a reading of the same proof, a second program for the files for the bound 42, runs for its second family, and an encoding of the first family, with the runs for 566 of its 622 pieces.
- *Leo Ubbiali* (Claude Opus 5.5 and 5.6): an independent encoding of the formulas 108 to 111, and an encoding of the second family for the bound 42, with the runs for some of its pieces.
- *Josh McStay* (Claude Opus 5 and 5.6): another encoding for the bound 42, with the runs for some of its pieces, and an independent encoding of the four last cases in an earlier version of the argument, which is not in the paper.
- *Johann Klopp* (Claude Opus 5.6): the bound of six points on one side, with the first formula for it.
- *Lorenz Köbis* and *Lukas Koebis*: the joint work of 24 and 25 December 2026 from which this paper and the earlier ones came. Their parts are described in the paper for [68](https://hexagonmath.org/2612.07752).

The authors are grateful to Carlos Rey González and Ali Uyar, whose public work the bounds 44 and 42 depend on, and to Michael Schroeder, who first proved the bound 25 for points in the plane. The formulas T24 and Y12 are Uyar's. The reduction for the bound 22 is Rey González's. It uses Y12 and nine formulas of Uyar's family S with one fewer point. The idea to name points by diagrams is from a description by Jiho Lee ([erdos-szekeres-lean](https://github.com/CuteSurtr/erdos-szekeres-lean)), after Michael Schroeder ([Theorem 5.2](https://doi.org/10.5281/zenodo.22842891)).

## Licence

The code is under the [MIT licence](LICENSE), except for the Lean files in [lean](lean), which are under the [Apache licence 2.0](lean/LICENSE). See [NOTICE](check/bound42/older/NOTICE) for the origin of the files in `check/bound42/older`.

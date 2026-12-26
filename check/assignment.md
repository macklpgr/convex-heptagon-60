# From a counterexample to an assignment

Each formula describes a situation that the paper excludes. If the situation occurred in some signed order, the values below would satisfy every clause. The formula is unsatisfiable, so the situation does not occur. That each clause is true is proved in the paper *Every 60 points contain a convex heptagon*, Section "The formulas". No program checks this step. This file says where the statements of the paper are in the programs.

The formulas for the bound 42 are treated in [bound42](bound42/README.md).

## Which situation, which program

| formulas | program | situation, by the title of the subsection in the paper | names |
|---|---|---|---|
| 1 to 3 | [sides.cpp](sides.cpp) | Formulas 1 to 3 | `H`, paths `wing[0]` on the left and `wing[1]` on the right |
| 4 | [last_pairs.cpp](last_pairs.cpp) | not used. See "Formula 4" in the paper for 63 | |
| 5, 6 | [cycle.cpp](cycle.cpp), [cycle30.cpp](cycle30.cpp) | Formulas 5 and 6 | `mid` is h, f1, ..., f5. `W` are the paths, `witnesses` the two more names on each side |
| 7 | [obstruct.cpp](obstruct.cpp) | Formula 7 | `mid` is the cup from h to v. `w` are the paths |
| 8 to 12 | [closed.cpp](closed.cpp), [closed_extra.cpp](closed_extra.cpp) | Formulas 8 to 12 | `hrow` is the path that starts at H. `outliers` are the three more names |
| 13 | [removable.cpp](removable.cpp) | Formula 13 | `x`, and `p` for the point y of the paper. `U0`, `W1` are u, v |
| 14 | [one_side.py](one_side.py) | Formula 14 | as in the paper |
| 15 to 107 | [five.cpp](five.cpp) and the programs that include it | Formulas 15 to 107 | `point[0]`, `point[1]` are the payments, `A0`, `B0` the names w1, w2, `path0` the six paths |
| 108 to 111 | [corners_tail.cpp](corners_tail.cpp), [corners.cpp](corners.cpp) | Formulas 108 to 111 | `D` are the lists E, `R` the six-cups R, `S` the names c, d, e |
| 112 to 197 | [moved.cpp](moved.cpp), [moved_split.cpp](moved_split.cpp) | Formulas 112 to 197 | as for 15 to 107, and `LL` for B, b, w, p, H and `RR` for a, u, P |

The points of a path are always s, b, c, d, p, e. On the right side they are read from right to left.

## Truth values and clauses

Variable 1 is true, and the first clause says so. In the programs `T` is the literal 1 and `F` the literal -1 (`Y` and `N` in `chain.hpp`). `add` leaves out clauses with a true literal and drops false literals. What is known in advance is inserted as a constant. `fresh` or `var` gives a new variable. `both` and `any` give a variable that is equivalent to a conjunction or a disjunction.

## Order, signs, ranks

| paper | five, moved, sides, removable | chain.hpp | order.hpp | one_side.py |
|---|---|---|---|---|
| i < j | `L[i][j]` | `lt` | `lt` | `lt` |
| i = j | `eq[i][j]` | `tied` | neither `lt[i][j]` nor `lt[j][i]` | the same |
| [i,j,k] = + | `s[i][j][k]` | `sg` | `sg` | `turn` |
| I(i,j) ≥ r | `I(i,j,0,r)` | `rnk[i][j][0][r]` | `I(i,j,0,r)` | `I(i,j,r)` |
| D(i,j) ≥ r | `I(i,j,1,r)` | `rnk[i][j][1][r]` | `I(i,j,1,r)` | `X(i,j,r)` |
| O(i,j) ≥ r | `O(i,j,0,r)` | `rnk[i][j][2][r]` | `O(i,j,0,r)` | `O(i,j,r)` |
| W(i,j) ≥ r | `O(i,j,1,r)` | `rnk[i][j][3][r]` | `O(i,j,1,r)` | `Y(i,j,r)` |

A sign has one variable for three names, whatever their order in the arguments. It is the sign in the order of the points. If two of the three names are the same point, it is set true. A rank variable also says that i < j. Ranks and labels count chains of the whole signed order, with points that have no name.

In `corners.cpp` and `corners_tail.cpp` there is one order for each of the three views, and `chi` is the orientation of three names, `ia` says that two names are different points. The clauses of `Projection::init` connect `chi` with the signs in the views.

## Chains

| meaning when true | five, moved, sides, removable | chain.hpp | order.hpp |
|---|---|---|---|
| four-chain from i that ends with j, k | `A[i][j][k][c]` | `s4` | `A` |
| four-chain from i to k | `W[i][k][c]` | `has4` | `B` |
| five-cup from i that ends with j, k | `U[i][j][k]` | `s5` | `C` |
| six-cup from i to k | `V[i][k]` | `has6` | `D` |

Here c = 0 is a cup and c = 1 a cap. In formulas 15 to 107 and 112 to 197 these variables are about chains whose points all have names. In the others they are about all chains.

`live` and `high` in the programs of the first column stand in no clause that restricts anything. They come from older versions of the programs and are kept, because the numbers of the variables, and so the hashes, depend on them.

## Cells and labels

`pin(0,i,r,m)` is π(i;r,m): some point w < i has I(w,i) ≥ r and D(w,i) ≥ m. `pin(1,i,r,m)` is π'(i;r,m), with O and W and a point after i. `tag(i,0,λ)` says that the start label of i is λ, and `tag(i,1,λ)` the same for the end label. `before[i]` is true if a named end is before i, and `after[i]` if a named start is after i.

## Clause groups and functions

| group in the paper | functions |
|---|---|
| (G1), (G4) | `order`, and `paths` for the four-sign rule. In `chain.hpp`: `init`, `axioms` |
| (G2), (G3), end rules | `ranks` |
| (G5) to (G7) | `ranks`, `paths` |
| (D1) to (D5) | `young`, `edge` |
| edge rule | `edge` |
| (P), pairs of paths | `paircuts` |
| formulas 15 to 107: (1) to (5) | `initial`, `limits` |
| (6), protected payments | `protect` |
| (R1), (R2) | `tighten` in [r1.hpp](r1.hpp) |
| (R3), (R4) | `insider` in [r3.hpp](r3.hpp) |
| (R5), (R6) | `circuit` in [r5.hpp](r5.hpp) |
| (R7), (R8) | `connectcuts` in [r7.hpp](r7.hpp) |
| (R9), (R11) | `nestedcuts`, `outerfronts` in [r9.hpp](r9.hpp) |
| (R10) | `fronts` in [r10.hpp](r10.hpp), and in [r10_six.hpp](r10_six.hpp) for the pairs 43 and 55 |
| (R12) | `split31` in [r12.hpp](r12.hpp) |
| (R13) | `bands` in [r13.hpp](r13.hpp) |
| (R14) to (R16), and the cases with e < s | `matrix`, `splitcount` in [r14.hpp](r14.hpp) |
| (R17), (R18) | `narrow` in [r17.hpp](r17.hpp) |
| (R19) to (R21) | `grids` in [r19.hpp](r19.hpp) |
| formulas 112 to 197: (7) to (11) | `anchors`, `roots` in [moved.cpp](moved.cpp) |
| (12) | `main` in [moved_split.cpp](moved_split.cpp) |

In the function names `d` is the side. For d = 1 the same clause is written for the reversed order.

## Which row has which case

- For `five`, `five_basis`, `five_overlap`, `five_touch`, `five_apart` and `five_six` the first parameter is the number of a pair of lists of labels, 1 to 63. For `moved` and `moved_split` it is a number from 1 to 78. The two tables are in the paper and in `patterns` in [five.cpp](five.cpp) and [moved.inc](moved.inc).
- The pairs 24, 43 and 55 of the first table and the pair 20 of the second one are split by the position of the last start s and the first last point e of the six paths: 0 for s < e, 1 for s = e, and two digits for e < s. The digits are explained at the end of "Further clauses for six pairs of lists".
- For `corners` and `corners_tail` the first parameter is the word of the four cases, 111, 112, 122, 222.

A program may leave out a true clause. This makes a formula weaker, and a refutation of it proves at least as much. The paper says where this is done.

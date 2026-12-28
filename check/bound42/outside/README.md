# Outside replays of the bound 42

The formulas of the groups 43 to 46 were first refuted by AI systems of Wilhelm Klopp. This folder lists the later refutations by AI systems of five other authors: Mack Grenfell, James Robert Brisbourne, Dave Askey, Leo Ubbiali and Josh McStay. **No person has checked them.**

**All 4,047 pieces are covered, no set of unused names is left out.**

```sh
python3 count.py          # some seconds, only the standard library
python3 count.py --list   # also prints the pieces that still have a hole
python3 count.py --sets   # prints every uncovered set of unused names
```

`count.py` ends with the exit status 1 as long as a piece has a hole.

[second_count.py](second_count.py) is a second counter. Another AI system wrote it from the paper and the table, before it saw `count.py`. On 26 December 2026 both agreed on all 262,143 sets.

```sh
python3 second_count.py outside.tsv ../pieces.tsv
```

## The table

[outside.tsv](outside.tsv) has one line for each run: a formula that was refuted and whose certificate was then replayed. Some formulas occur more than once.

| column | meaning |
|---|---|
| position | place in the list of the 4,029 pieces of the groups 43, 44, 45, shuffled with a fixed seed before the runs. 4029 to 4046 are the 18 pieces of the group 46. `count.py` builds the list |
| group | 43, 44, 45 or 46 |
| missing | the names (diagrams) that the piece says are unused |
| cut | which unused names the piece names: `largest`, `smallest`, or `all fixed` if no name is open. The same four names can still leave names open in the other cut. `unknown`: the author did not say. Such rows count for nothing |
| open | the names about which the piece says nothing. All other names are used. The column `part` can fix more |
| part | `whole`, or what the formula says in addition: `+2210` used, `-2210` unused. `C>=5`: at least 5 names of the cup group are used. `A>=7`: at least 7 names of the cap group. `+3111` is a name outside the 18 |
| author | the author whose system made the run |
| encoding | `same formula`: the whole formula with the hash `sha256` in [pieces.tsv](../pieces.tsv). The first run often solved only a part of its clauses. `subset of its clauses`: some of its clauses and the same unit clauses. `own encoding`: a formula by a program of the author. The rows of this kind by Mack Grenfell in the group 43 are an exception, see below |
| sha256 | the hash of the formula that was solved. For 64 rows by Josh McStay only the first 16 digits are known. The other rows alone already cover all cases |
| steps | the number of steps that the replay accepted |
| checker | the program that replayed the certificate: [es7.py](../../es7.py), or a program of the author in C++ |
| evidence | `table`: the author gave hash and steps for this formula. `statement`: the author only wrote that it was refuted and replayed. Then hash and steps are empty, or steps is the sum over all parts. No row of this kind is left |

## The two cuts of the group 43

A piece of the group 43 names four unused names, but more than four may be unused. The first run names the four **largest** unused ones and leaves the smaller names open, while some of the other encodings name the four **smallest** and leave the larger names open. So the same four names stand for different cases in the two cuts, and one refuted formula for them doesn't settle both.

Example: if exactly 1100, 2000, 1110, 3000, 3100 are unused, this case belongs to the piece 2000, 1110, 3000, 3100 in the cut `largest`, and to the piece 1100, 2000, 1110, 3000 in the cut `smallest`.

`count.py` therefore goes through all 261,156 sets of four or more unused names, and through every piece of the groups 44 to 46, where nothing is open. It also prints how many positions are closed in one single cut, but that number alone proves nothing. Three controls are part of each run: it removes one row, it swaps the cut of one row, and it removes one of the 153 joint rows of the group 45. Each time a hole must appear.

## What the table shows

- For every piece without a hole, the formulas of other authors together contain all of its cases. Parts of one piece may come from different authors, if they leave the same names open. `count.py` checks this from the columns `missing`, `open` and `part`. For the group 45 it also uses the argument for 27 points, see below.
- The rows `same formula` have the hash and the unit clauses of [pieces.tsv](../pieces.tsv), and `count.py` compares them. There is one exception: position 1250 was refuted whole, and `pieces.tsv` has it only in parts. Its hash stands in both counters.

## What it does not show

- **That the runs took place.** The certificates are not here. Hashes and steps are those that the authors gave.
- **That an own encoding says what the paper says.** It is a second reading of the same text. The systems of James Robert Brisbourne and Josh McStay had read the program of the first run before they wrote theirs. Leo Ubbiali's system states that it had read no other code.
- **One more encoding by Mack Grenfell in the group 43.** The rows with this name and `own encoding` in this group are runs of [James Robert Brisbourne's programs](../second/brisbourne), with the unit clauses of the cut `largest`. The programs are Brisbourne's, the runs and the replays are Grenfell's. The formulas belong to Brisbourne's encoding. Only in the group 45 did Grenfell's system write an encoding of its own.
- **That each row could be checked alone.** For `subset of its clauses` the hash was recomputed from the clause lists of this folder when the table was made, for all but a few rows, whose lists of clauses are not here. For the own encodings the columns `missing`, `cut` and `open` come from the programs and texts of the authors. For 46 of James Robert Brisbourne's rows, 36 of them in the group 43, the formula was written again with the programs of that encoding, and the hashes are equal. The other rows rest on the same rule in these programs. For Leo Ubbiali's first rows the cut follows from the parts of position 2182, and for the later ones from their tables, for Josh McStay's rows only from a description of the cut by the author's system.
- **The 153 rows of the group 45 by Mack Grenfell** count only together. If one of them is missing, both counters use none of them. They say that there are no 27 points of the kind in question of which at least 18 are small. This settles the weight 45, but the rows do not belong to single pieces. Their names are given here after the exchange of the two coordinates, as in the other rows. The program and the argument are in [second/grenfell](../second/grenfell/README.md).
- `count.py` would count rows with `statement` in a column of their own. `second_count.py` leaves out an empty part at position 3365, which says that 3300 is unused although the piece says that it is used. Nothing depends on this row.
- **Changed on 28 December 2026:** five rows were run again by their authors' systems and now have full hashes. These are the rows of Josh McStay at the positions 3616, 3872 and 3876, which had 16 digits, and the rows of Leo Ubbiali at the positions 1 and 11, which had no hash. The new formulas are other selections of clauses, so hashes and steps differ from those of the first runs. Both counters were run again and find no hole.
- The eleven older formulas are not in these tables.

## The first family, the weight 47 and the bound 25

[first.tsv](first.tsv) has one line for each of the 622 pieces of the first family. `number` is the number in [pieces.tsv](../pieces.tsv), up to the exchange of the two coordinates. The numbers in Askey's [pieces.py](../second/askey/pieces.py) are others. `unused` are the three unused names of the side `U'` in the formula that was solved.

- 566 pieces: runs by an AI system of Dave Askey, with [lab.py](../second/askey/lab.py) (`lab.py 17 17 OUT` writes the uncut formula, SHA-256 of `OUT` `54a14df4cdab6c55997e5e712ea67c861e11a82da6824b088fcf27d0ac23e03e`) and 20 unit clauses for each piece. The 566 hashes were computed again from this folder and are equal.
- 56 pieces: runs by an AI system of Mack Grenfell. The formulas are those of `pieces.tsv`, and the hashes are equal.

The weight 47 (11,637,994 steps) and the bound 25 (1,090,060 steps) were also solved and replayed again by an AI system of Mack Grenfell. The hashes are those of [uncut.tsv](../uncut.tsv).

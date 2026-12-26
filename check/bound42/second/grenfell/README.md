# The weight 45 with 27 points

By an AI system of Mack Grenfell (GPT-6 Codex). No person has checked it.

[weight.cpp](weight.cpp) writes 153 formulas. Together they prove one statement:

> Let Y and y be as in the proposition on one side in the paper. Then Y does not have at least 27 points of which at least 18 are small.

**Why this settles the weight 45.** There Y has exactly 18 small points and weight at least 45, so |Y| ≥ 45 − 18 = 27. The formulas do not match the 153 pieces of the first run one by one. So the 153 rows in [outside.tsv](../../outside/outside.tsv) count only together.

**Why 27 points are enough.** Choose a set X of 27 points of Y. It contains y, the first two points of Y, and at least 18 small points. This is possible, because the first two points are small. The four points of the cup after y are kept as well. Fewer points give fewer chains. So a small point of Y is small in X, and no point of X ends five-chains of both signs. Diagrams can change, and further points can become small. The formula uses the diagrams in X.

**The cut.** X has at least 18 small points, and they have different small diagrams. The first two are 0000 and 1000. Take these two and 16 other small points. Their 18 diagrams leave out two of the other 18 small diagrams, which gives 153 cases.

**19 or 20 small points.** The other nine points have no fixed diagram, and no clause says that they are not small. So the formulas also cover the case that X has 19 or 20 small points.

## The clauses

The formula has 27 + 4 points: 18 with a given small diagram, nine others, and the four points after y. The variables describe the order, the signs, the ranks and diagrams inside these 31 points, the last of the 27 points, and four-chains with given ends.

- The two points with the diagrams 0000 and 1000 come first, the four points last. If one diagram contains another, its point comes later. The nine others are numbered in their order.
- Diagrams, ranks, the four-sign rule and the cup that begins with y: as in (T1) to (T8), also for the ranks O and W.
- A turn before the edge from y to the next point is negative, because otherwise there is a six-cup.
- A chain with five points and one of the other sign with four points do not have the same ends.
- At most 23 of the 27 points end no five-cap and at most 25 end no five-cup. These are the known bounds (i) and (ii) of the paper. At least four and at least two of the nine others end such a chain.

## Check it

```sh
python3 check45.py              # writes the 153 formulas and compares their hashes with outside.tsv, one minute
python3 check45.py 3320,3330    # also solves this one and replays the certificate
python3 control.py              # a set of signs with 23 + 4 points and weight 43
```

With 23 points, all 20 small diagrams and weight 43 the formula is satisfiable: `weight OUTPUT.cnf 23 none 3`. [control.json](control.json) has the signs of a solution, and `control.py` computes chains, ranks and diagrams again from the signs alone.

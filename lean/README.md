# Lean files for the bound 42

These 18 files by Wilhelm Klopp (AI systems, directed by Wilhelm Klopp) prove in Lean 4 that every signed order without a six-cup has at most 42 points, **provided that the formulas of the paper are unsatisfiable**. The theorem is `keptBound_42_of_runs` in `Heptagon/Chain43/Main.lean`.

They are an addition to the public repository [convex-heptagon-lean](https://github.com/macklpgr/convex-heptagon-lean) at commit `8c9106a` and don't build without it. No file of that repository is changed.

## Build

Lean 4.37.1 and Mathlib v4.37.1, as fixed in that repository. Run this in the folder that contains `convex-heptagon-60`:

    git clone https://github.com/macklpgr/convex-heptagon-lean
    cd convex-heptagon-lean
    git checkout 8c9106a
    cp -R ../convex-heptagon-60/lean/Heptagon .
    lake exe cache get
    lake build Heptagon.Chain43.Main

## Axioms

    import Heptagon.Chain43.Main
    #print axioms Heptagon.keptBound_42_of_runs

The output was the same on the machines of Wilhelm Klopp and of Mack Grenfell, in two separate builds:

    'Heptagon.keptBound_42_of_runs' depends on axioms: [propext, Classical.choice, Quot.sound]

## What Lean does not check

- That the formulas are unsatisfiable. This is a hypothesis of the theorem. The programs that write, solve and replay them and the records of the runs are in [check/bound42](../check/bound42). The certificates are not stored.
- That the files given to the solver are the formulas in Lean. This was compared by programs, see the paper.
- The first part of the paper, that is, the step from the bound b to b + 18.

License: Apache 2.0, copyright 2026 Wilhelm Klopp, see [LICENSE](LICENSE).

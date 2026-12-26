module

public import Heptagon.Chain43.Chain
public import Heptagon.UZ.Main
public import Heptagon.Term.Main
public import Heptagon.Term.Tails

/-!
# What the bound 42 rests on

`keptBound_of_runs`: for every `M` from 27 to 42, at most `M` points of a signed order without a 6-cup, a 6-cap and "a cup and a cap with common ends and 9 points together", if the
listed formulas are unsatisfiable.

The hypotheses are statements "this formula is unsatisfiable" and nothing else. All bounds share the formulas of `Shared`. The bound `M` needs one cell with two sides, `k` points each
with `k = M - 25`, and the lists `row n` for `M < n ≤ 42`: each step down needs the lists of the step before and one more, and a new cell. `M = 42` is the cell `(17, 17)` and no
further list. For other cells: `Chain43.keptBound_of_sides`, for any cell `(k, k)` with `k ≤ M - 19`.

Lean checks no certificate here: that the formulas are unsatisfiable is what the SAT solver and the replay program say. The numbers
of formulas are in `runs_count` and `cell_count`. For small `M` some of the formulas are satisfiable, of course.
-/

@[expose] public section

namespace Heptagon

open Heptagon.Cnf Chain43 Term

/-- The formulas that all these bounds use. -/
structure Shared : Prop where
  /-- at most 23 points without a 5-cap, if the last one starts a 5-cup (one formula) -/
  t24 : ES7.T24Unsat
  /-- at most 22 points without a 5-cup, if the last one starts a 5-cup (ten formulas) -/
  same23 : ES7.Same23Unsat
  /-- at most 25 points without a 5-cap (one formula) -/
  c26 : Unsat Own.c26.base
  /-- one side, at most 16 points that end no 5-chain, weight 43 (3,060 formulas) -/
  s16 : Refuted t43le16
  /-- one side, 17 points, weight 44 (816 formulas) -/
  s17 : Refuted t44_17
  /-- one side, 18 points, weight 45 (153 formulas) -/
  s18 : Refuted t45_18
  /-- one side, 19 points, weight 46 (18 formulas) -/
  s19 : Refuted t46_19
  /-- one side, 20 points, weight 47, the last point ends a 5-chain (one formula) -/
  s20 : Unsat (base p47_20_YP)

/-- Two sides with `k` points each: all pieces are unsatisfiable. -/
def TwoSides (k : ℕ) : Prop := ∀ M ∈ UZ.pieces k, Unsat (UZ.base k k ++ UZ.units M)

theorem Shared.bound25 (r : Shared) : Own.Bound25 := Own.bound25 r.c26

/-- A list `row n`: weight at most `n - 1` for at most `n - 27` points. -/
theorem Shared.row (r : Shared) {n u : ℕ} (h : Refuted (row n)) (hn : 27 ≤ n) (hu : u + 27 ≤ n) : NoHead u n :=
  h.noHead r.bound25 (tail23 r.t24) (Nat.zero_le u) (show u ≤ n - 27 by omega) rfl (le_refl 23) (le_refl 25) (hw := show n - 27 + 20 ≤ n by omega)

/-- One side with `u ≥ 16` points: weight at most `u + 26`. -/
theorem Shared.large (r : Shared) (u : ℕ) (h1 : 16 ≤ u) (h2 : u ≤ 20) : NoHead u (u + 27) := by
  have b := r.bound25
  have t := tail23 r.t24
  obtain rfl | rfl | rfl | rfl | rfl : u = 16 ∨ u = 17 ∨ u = 18 ∨ u = 19 ∨ u = 20 := by omega
  · exact r.row (n := 43) r.s16 (by norm_num) (by norm_num)
  · exact r.s17.noHead b t le_rfl le_rfl
  · exact r.s18.noHead b t le_rfl le_rfl
  · exact r.s19.noHead b t le_rfl le_rfl
  · exact noHead_20 b t (tail22 (Signed44.same23 r.same23)) r.s20

/-- **At most `M` points**, for signs with the four-point rule, `27 ≤ M ≤ 42`: the shared formulas, two sides with `M - 25` points each, and the lists for `M < n ≤ 42`. -/
theorem keptBound_of_runs {M : ℕ} (h27 : 27 ≤ M) (h42 : M ≤ 42) (r : Shared) (cell : TwoSides (M - 25)) (rows : ∀ n, M < n → n ≤ 42 → Refuted (row n)) : KeptBound M := by
  have rows' : ∀ n, M < n → n ≤ 43 → Refuted (row n) := fun n h1 h2 => by
    rcases Nat.lt_or_ge 42 n with h | h
    · obtain rfl : n = 43 := by omega
      exact r.s16
    · exact rows n h1 h
  refine keptBound_of_sides (k := M - 25) (by omega) (by omega) ⟨fun u hu => ?_, UZ.noSplit_of_pieces (by omega) cell⟩
  rcases Nat.lt_or_ge (u + 27) (M + 1) with h | h
  · rw [show max (M + 1) (u + (M + 1 - (M - 25)) + 1) = M + 1 by omega]
    exact r.row (rows' _ (by omega) (by omega)) (by omega) (by omega)
  · rw [show max (M + 1) (u + (M + 1 - (M - 25)) + 1) = u + 27 by omega]
    rcases Nat.lt_or_ge u 16 with h1 | h1
    · exact r.row (rows' _ (by omega) (by omega)) (by omega) le_rfl
    · exact r.large u h1 hu

/-- **At most 42 points.** -/
theorem keptBound_42_of_runs (r : Shared) (c17 : TwoSides 17) : KeptBound 42 :=
  keptBound_of_runs (by norm_num) le_rfl r c17 fun n h1 h2 => absurd h1 (not_lt.2 h2)

/-- The numbers of formulas in the lists for one side. -/
theorem runs_count : (Term.pieces (row 43)).length = 3060 ∧ (Term.pieces t44_17).length = 816 ∧ (Term.pieces t45_18).length = 153 ∧ (Term.pieces t46_19).length = 18 := by
  decide +kernel

/-- The number of formulas for two sides with 17 points. -/
theorem cell_count : (UZ.pieces 17).length = 622 := by
  decide +kernel

end Heptagon

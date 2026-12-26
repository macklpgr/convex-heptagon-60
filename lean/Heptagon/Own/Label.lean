module

public import Heptagon.Own.Formula
public import Heptagon.Cover22.FactsPaths
public import Heptagon.Ballot

/-!
# Labels of points

`Pic C cup K`: the set `K` with signs that satisfy the four-point rule belongs to the class `C`. `R u x y`: edges of a longest chain of colour `u` with the
last edge `x, y`. `lab x`: the label of `x`. Facts about the edge `x, y`: its pair of ranks lies in the label of `y` and not in the label of `x` (`cell`), so different points
have different labels.
-/

@[expose] public section

open Finset

namespace Heptagon.Own

open FourCap Cover22

variable {P : Type} [LinearOrder P]

/-- `K` belongs to the class `C`. -/
structure Pic (C : Cf) (cup : P → P → P → Prop) (K : Finset P) : Prop where
  rule : FourPointRule cup
  cups : NoCup cup (C.cb + 2) K
  caps : NoCap cup (C.ca + 2) K
  seven : NoSeven cup K

section Defs

variable (C : Cf) (cup : P → P → P → Prop) (K : Finset P)

open scoped Classical in
/-- Edges of a longest chain of colour `u` that ends with the edge `x, y`. -/
noncomputable def R (u : Bool) (x y : P) : ℕ := rk (col cup u) K x y

/-- Edges of a longest cup that ends with an edge `w, x` such that a cap with `a` edges ends with it too. -/
noncomputable def ht (a : ℕ) (x : P) : ℕ := (K.filter fun w => a ≤ R cup K false w x).sup fun w => R cup K true w x

/-- The label. -/
noncomputable def lab (x : P) : St := (List.range C.ca).map fun i => ht cup K (i + 1) x

end Defs

variable {C : Cf} {cup : P → P → P → Prop} {K : Finset P} {x y z w : P} {u : Bool} {a b : ℕ}

theorem R_mem (h : 1 ≤ R cup K u x y) : x ∈ K ∧ y ∈ K ∧ x < y := by
  classical
  exact rk_mem h

theorem one_le_R (hx : x ∈ K) (hy : y ∈ K) (h : x < y) : 1 ≤ R cup K u x y := by
  classical
  exact one_le_rk hx hy h

theorem le_ht (hw : w ∈ K) (h : a ≤ R cup K false w x) : R cup K true w x ≤ ht cup K a x :=
  le_sup (f := fun w => R cup K true w x) (mem_filter.2 ⟨hw, h⟩)

theorem ht_spec (h : 1 ≤ ht cup K a x) : ∃ w ∈ K, a ≤ R cup K false w x ∧ R cup K true w x = ht cup K a x := by
  have hne : (K.filter fun w => a ≤ R cup K false w x).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    rw [ht, h0, sup_empty] at h
    exact absurd h (by simp)
  obtain ⟨w, hw, he⟩ := exists_mem_eq_sup _ hne fun w => R cup K true w x
  exact ⟨w, (mem_filter.1 hw).1, (mem_filter.1 hw).2, he.symm⟩

theorem ht_anti (h : a ≤ b) : ht cup K b x ≤ ht cup K a x :=
  Finset.sup_mono fun _ hw => mem_filter.2 ⟨(mem_filter.1 hw).1, h.trans (mem_filter.1 hw).2⟩

namespace Pic

variable (G : Pic C cup K)

include G

theorem R_step (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) (h1 : x < y) (h2 : y < z) (h : col cup u x y z) : R cup K u x y + 1 ≤ R cup K u y z := by
  classical
  exact rk_step (G.rule.col u) hx hy hz h1 h2 h

omit G in
theorem R_pred (h : 2 ≤ R cup K u y z) : ∃ x ∈ K, x < y ∧ col cup u x y z ∧ R cup K u y z ≤ R cup K u x y + 1 := by
  classical
  exact rk_pred h

theorem no (u : Bool) : NoCup (col cup u) (C.top u + 2) K := by
  cases u
  · exact fun A hA hc => G.caps A hA (isCap_col.1 hc)
  · exact noCup_true.2 G.cups

theorem R_le : R cup K u x y ≤ C.top u := by
  classical
  by_contra! h
  obtain ⟨A, hA, hc, hn, _⟩ := rk_spec (c := col cup u) (Q := K) (x := x) (y := y) (Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt h))
  obtain ⟨B, hB, hB'⟩ := exists_subset_card_eq (s := A) (n := C.top u + 2) (by rw [hn]; exact Nat.succ_le_succ h)
  exact G.no u B (hB.trans hA) (hc.mono hB) hB'

theorem ht_le : ht cup K a x ≤ C.cb := Finset.sup_le fun _ _ => G.R_le (u := true)

theorem ht_zero (h : C.ca < a) : ht cup K a x = 0 := by
  by_contra h0
  obtain ⟨w, _, hw, _⟩ := ht_spec (Nat.one_le_iff_ne_zero.2 h0)
  exact absurd (hw.trans (G.R_le (u := false))) (not_le.2 h)

theorem h_lab (h : 1 ≤ a) : (lab C cup K x).h a = ht cup K a x := by
  unfold St.h lab
  by_cases h1 : a ≤ C.ca
  · have h2 : a - 1 < C.ca := by omega
    simp [List.getD_eq_getElem?_getD, h2, Nat.sub_add_cancel h]
  · rw [G.ht_zero (not_le.1 h1)]
    have h2 : C.ca ≤ a - 1 := by omega
    simp [List.getD_eq_getElem?_getD, h2]

/-- The pair of ranks of an edge `x, y` does not lie in the label of `x`. -/
theorem ht_lt (hx : x ∈ K) (hy : y ∈ K) (h : x < y) : ht cup K (R cup K false x y) x < R cup K true x y := by
  by_contra! h1
  have h2 := one_le_R (cup := cup) (u := true) hx hy h
  obtain ⟨w, hw, h3, h4⟩ := ht_spec (h2.trans h1)
  have h5 := (R_mem (show 1 ≤ R cup K true w x by omega)).2.2
  by_cases hc : cup w x y
  · have := G.R_step (u := true) hw hx hy h5 h (by simpa [col] using hc)
    omega
  · have := G.R_step (u := false) hw hx hy h5 h (by simpa [col] using hc)
    omega

theorem lab_ne (hx : x ∈ K) (hy : y ∈ K) (h : x < y) : lab C cup K x ≠ lab C cup K y := by
  intro he
  have h1 := G.ht_lt hx hy h
  have h2 := le_ht (cup := cup) (x := y) hx (le_refl (R cup K false x y))
  have h3 := one_le_R (cup := cup) (u := false) hx hy h
  rw [← G.h_lab h3, he, G.h_lab h3] at h1
  omega

theorem lab_inj (hx : x ∈ K) (hy : y ∈ K) (h : lab C cup K x = lab C cup K y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd h (G.lab_ne hx hy h1)
  · exact h1
  · exact absurd h.symm (G.lab_ne hy hx h1)

omit G in
theorem R_pred_ht (h : 1 ≤ a) (h2 : a + 1 ≤ R cup K false x y) : 1 ≤ ht cup K a x := by
  obtain ⟨w, hw, hwx, _, h3⟩ := R_pred (u := false) (show 2 ≤ R cup K false x y by omega)
  have hx := (R_mem (show 1 ≤ R cup K false x y by omega)).1
  exact (one_le_R hw hx hwx).trans (le_ht hw (by omega))

theorem le_width : R cup K false x y ≤ (lab C cup K x).width + 1 := by
  have h1 := G.R_le (u := false) (x := x) (y := y)
  unfold St.width lab
  rw [List.countP_map]
  have h2 : (List.range (R cup K false x y - 1)).countP ((fun s : ℕ => decide (0 < s)) ∘ fun i => ht cup K (i + 1) x) = R cup K false x y - 1 := by
    rw [List.countP_eq_length.2, List.length_range]
    intro i hi
    rw [List.mem_range] at hi
    have := R_pred_ht (cup := cup) (K := K) (x := x) (y := y) (a := i + 1) (by omega) (by omega)
    simp only [Function.comp, decide_eq_true_eq]
    omega
  have h3 := (List.range_sublist.2 (show R cup K false x y - 1 ≤ C.ca from (Nat.sub_le _ _).trans h1)).countP_le
    (p := (fun s : ℕ => decide (0 < s)) ∘ fun i => ht cup K (i + 1) x)
  omega

theorem le_first (hx : x ∈ K) : R cup K true x y ≤ ht cup K 1 x + 1 := by
  by_cases h2 : 2 ≤ R cup K true x y
  · obtain ⟨w, hw, hwx, _, h3⟩ := R_pred h2
    have := le_ht (cup := cup) hw (one_le_R (cup := cup) (u := false) hw hx hwx)
    omega
  · omega

/-- The pair of ranks of an edge is one of `cells`. -/
theorem cell (hx : x ∈ K) (hy : y ∈ K) (h : x < y) : (R cup K false x y, R cup K true x y) ∈ C.cells (lab C cup K x) (lab C cup K y) := by
  have a1 := one_le_R (cup := cup) (u := false) hx hy h
  have b1 := one_le_R (cup := cup) (u := true) hx hy h
  have a2 : R cup K false x y ≤ C.ca := G.R_le (u := false)
  have b2 : R cup K true x y ≤ C.cb := G.R_le (u := true)
  have h1 := G.ht_lt hx hy h
  have h2 := le_ht (cup := cup) (x := y) hx (le_refl (R cup K false x y))
  have h3 := G.le_width (x := x) (y := y)
  have h4 := G.le_first (y := y) hx
  unfold Cf.cells
  rw [List.mem_flatMap]
  refine ⟨R cup K false x y - 1, List.mem_range.2 (by omega), List.mem_map.2 ⟨R cup K true x y - 1, List.mem_filter.2 ⟨List.mem_range.2 (by omega), ?_⟩, ?_⟩⟩
  · rw [Nat.sub_add_cancel a1, G.h_lab le_rfl, G.h_lab a1, G.h_lab a1]
    simp only [Nat.ble_eq, Nat.blt_eq, Bool.and_eq_true]
    omega
  · rw [Nat.sub_add_cancel a1, Nat.sub_add_cancel b1]

end Pic

theorem le_foldr_max {l : List ℕ} {n : ℕ} (h : n ∈ l) : n ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons m l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem foldr_min_le {l : List ℕ} {n m : ℕ} (h : n ∈ l) : l.foldr min m ≤ n := by
  induction l with
  | nil => simp at h
  | cons m l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

namespace Pic

variable (G : Pic C cup K)

include G

theorem fe (hx : x ∈ K) (hy : y ∈ K) (h : x < y) : C.fe (lab C cup K x) (lab C cup K y) = true := by
  have h1 := G.cell hx hy h
  unfold Cf.fe
  cases h2 : C.cells (lab C cup K x) (lab C cup K y) with
  | nil => rw [h2] at h1; simp at h1
  | cons => rfl

omit G in
theorem part_R : Cf.part u (R cup K false x y, R cup K true x y) = R cup K u x y := by cases u <;> rfl

theorem le_mx (hx : x ∈ K) (hy : y ∈ K) (h : x < y) : R cup K u x y ≤ C.mx u (lab C cup K x) (lab C cup K y) := by
  rw [← part_R]
  exact le_foldr_max (List.mem_map_of_mem (G.cell hx hy h))

theorem mn_le (hx : x ∈ K) (hy : y ∈ K) (h : x < y) : C.mn u (lab C cup K x) (lab C cup K y) ≤ R cup K u x y := by
  rw [← part_R]
  exact foldr_min_le (List.mem_map_of_mem (G.cell hx hy h))

end Pic

/-! ### The list of all labels -/

theorem mem_desc {k m : ℕ} {s : St} : s ∈ desc k m ↔ s.length = k ∧ s.Pairwise (· ≥ ·) ∧ ∀ i ∈ s, i ≤ m := by
  induction k generalizing m s with
  | zero =>
    simp only [desc, List.mem_singleton]
    exact ⟨fun h => by simp [h], fun h => List.length_eq_zero_iff.1 h.1⟩
  | succ k ih =>
    simp only [desc, List.mem_flatMap, List.mem_range, List.mem_map, ih]
    constructor
    · rintro ⟨x, hx, s, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨by simp [h1], List.pairwise_cons.2 ⟨h3, h2⟩, fun i hi => ?_⟩
      rcases List.mem_cons.1 hi with rfl | hi
      · omega
      · have := h3 i hi; omega
    · rintro ⟨h1, h2, h3⟩
      cases s with
      | nil => simp at h1
      | cons x s =>
        rw [List.pairwise_cons] at h2
        exact ⟨x, by have := h3 x (by simp); omega, s, ⟨by simpa using h1, h2.2, h2.1⟩, rfl⟩

theorem mem_states {s : St} (h : s ∈ desc C.ca C.cb) : s ∈ C.states := by
  unfold Cf.states
  rw [List.mem_flatMap]
  refine ⟨s.sum, List.mem_range.2 (Nat.lt_succ_of_le ?_), List.mem_filter.2 ⟨h, by simp⟩⟩
  obtain ⟨h1, _, h3⟩ := mem_desc.1 h
  have := List.sum_le_length_nsmul s C.cb h3
  rwa [h1, smul_eq_mul] at this

theorem of_mem_states {s : St} (h : s ∈ C.states) : s ∈ desc C.ca C.cb := by
  unfold Cf.states at h
  rw [List.mem_flatMap] at h
  obtain ⟨_, _, h⟩ := h
  exact (List.mem_filter.1 h).1

theorem Pic.lab_mem (G : Pic C cup K) (x : P) : lab C cup K x ∈ C.states := by
  refine mem_states (mem_desc.2 ⟨by simp [lab], ?_, fun i hi => ?_⟩)
  · unfold lab
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => ht_anti (by omega)
  · unfold lab at hi
    rw [List.mem_map] at hi
    obtain ⟨a, _, rfl⟩ := hi
    exact G.ht_le

end Heptagon.Own

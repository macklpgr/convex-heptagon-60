module

public import Heptagon.Own.Count

/-!
# The pieces

`Tops pre T`: the points `T` are, one after the other, the last points of `K` that are left when the later points `pre` are taken away. The unit
clauses of the piece with their labels hold (`units_ok`), and the labels pass the test `Cf.good` (`good_of_tops`). So a refuted piece doesn't
contain the labels of the last points of any set of the class (`not_closed`).
-/

@[expose] public section

open Finset

namespace Heptagon.Own

open FourCap Cover22 Heptagon.Cnf

variable {P : Type} [LinearOrder P] {C : Cf} {cup : P → P → P → Prop} {K : Finset P} {pt : St → P} {pre T : List P} {x y : P}

/-- `T` are the last points of `K` apart from `pre`, the very last first. -/
def Tops (K : Finset P) : List P → List P → Prop
  | _, [] => True
  | pre, t :: T => t ∈ K ∧ (∀ y ∈ K, t < y → y ∈ pre) ∧ (∀ p ∈ pre, t < p) ∧ Tops K (t :: pre) T

theorem Tops.mem (h : Tops K pre T) : ∀ t ∈ T, t ∈ K := by
  induction T generalizing pre with
  | nil => simp
  | cons t T ih =>
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact h.1
    · exact ih h.2.2.2 s hs

theorem Tops.lt (h : Tops K pre T) : ∀ t ∈ T, ∀ p ∈ pre, t < p := by
  induction T generalizing pre with
  | nil => simp
  | cons t T ih =>
    intro s hs p hp
    rcases List.mem_cons.1 hs with rfl | hs
    · exact h.2.2.1 p hp
    · exact ih h.2.2.2 s hs p (List.mem_cons_of_mem _ hp)

/-- One more last point. -/
theorem Tops.snoc (h : Tops K pre T) (hx : x ∈ K) (h1 : ∀ y ∈ K, x < y → y ∈ pre ∨ y ∈ T) (h2 : ∀ p ∈ pre, x < p) (h3 : ∀ p ∈ T, x < p) :
    Tops K pre (T ++ [x]) := by
  induction T generalizing pre with
  | nil => exact ⟨hx, fun y hy hxy => (h1 y hy hxy).resolve_right (by simp), h2, trivial⟩
  | cons t T ih =>
    refine ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2 (fun y hy hxy => ?_) (fun p hp => ?_) fun p hp => h3 p (List.mem_cons_of_mem _ hp)⟩
    · rcases h1 y hy hxy with h4 | h4
      · exact Or.inl (List.mem_cons_of_mem _ h4)
      · rcases List.mem_cons.1 h4 with rfl | h4
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h4
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact h3 _ List.mem_cons_self
      · exact h2 p hp

/-- As long as points are left there is one more last point. -/
theorem Tops.exists_snoc (h : Tops K [] T) (hT : T.length < #K) : ∃ x, Tops K [] (T ++ [x]) := by
  classical
  have h1 : (K \ T.toFinset).Nonempty := by
    rw [← card_pos]
    have h2 := le_card_sdiff T.toFinset K
    have h3 := T.toFinset_card_le
    omega
  obtain ⟨x, hx, hx'⟩ := exists_last h1
  rw [mem_sdiff, List.mem_toFinset] at hx
  have h2 : ∀ y ∈ K, x < y → y ∈ T := fun y hy hxy => by
    by_contra hyT
    exact absurd hxy (not_lt.2 (hx' y (mem_sdiff.2 ⟨hy, by rwa [List.mem_toFinset]⟩)))
  refine ⟨x, h.snoc hx.1 (fun y hy hxy => Or.inr (h2 y hy hxy)) (by simp) fun p hp => ?_⟩
  have h4 : ∀ {pre T : List P}, Tops K pre T → ∀ p ∈ T, ∀ y ∈ K, p < y → y ∈ pre ∨ y ∈ T := by
    intro pre T
    induction T generalizing pre with
    | nil => simp
    | cons t T ih =>
      intro h p hp y hy hpy
      rcases List.mem_cons.1 hp with rfl | hp
      · exact Or.inl (h.2.1 y hy hpy)
      · rcases ih h.2.2.2 p hp y hy hpy with h5 | h5
        · rcases List.mem_cons.1 h5 with rfl | h5
          · exact Or.inr List.mem_cons_self
          · exact Or.inl h5
        · exact Or.inr (List.mem_cons_of_mem _ h5)
  rcases lt_trichotomy x p with h5 | rfl | h5
  · exact h5
  · exact absurd hp hx.2
  · rcases h4 h p hp x hx.1 h5 with h6 | h6
    · simp at h6
    · exact absurd h6 hx.2

namespace Pic

variable (G : Pic C cup K)

include G

/-- The label of a later point does not lie in the label of an earlier one. -/
theorem not_le (hx : x ∈ K) (hy : y ∈ K) (h : x < y) : (lab C cup K y).le (lab C cup K x) = false := by
  rw [Bool.eq_false_iff]
  intro h1
  have a1 := one_le_R (cup := cup) (u := false) hx hy h
  have a2 : R cup K false x y ≤ C.ca := G.R_le (u := false)
  have h2 := G.ht_lt hx hy h
  have h3 := le_ht (cup := cup) (x := y) hx (le_refl (R cup K false x y))
  unfold St.le at h1
  rw [List.all_eq_true] at h1
  have h4 := Nat.le_of_ble_eq_true (h1 (R cup K false x y - 1) (List.mem_range.2 (by simp only [lab, List.length_map, List.length_range]; omega)))
  change (lab C cup K y).h _ ≤ (lab C cup K x).h _ at h4
  rw [G.h_lab a1, G.h_lab a1] at h4
  omega

theorem not_hole (h : Tops K pre T) (hy : y ∈ K) : Cf.holeIn (pre.map (lab C cup K)) (T.map (lab C cup K)) (lab C cup K y) = false := by
  induction T generalizing pre with
  | nil => rfl
  | cons t T ih =>
    have h1 := ih h.2.2.2
    rw [List.map_cons] at h1
    rw [List.map_cons, Cf.holeIn, h1, Bool.or_false, Bool.eq_false_iff]
    intro h2
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, not_exists, not_and] at h2
    obtain ⟨⟨h3, h4⟩, h5⟩ := h2
    rcases lt_trichotomy t y with h6 | rfl | h6
    · exact h5 y (h.2.1 y hy h6) rfl
    · exact h4 rfl
    · rw [G.not_le hy h.1 h6] at h3
      exact Bool.false_ne_true h3

theorem not_hole' (h : Tops K [] T) {s : St} (hs : Occ C cup K s) : Cf.holeIn [] (T.map (lab C cup K)) s = false := by
  obtain ⟨y, hy, rfl⟩ := hs
  exact G.not_hole (pre := []) h hy

theorem last_ok (hpt : ∀ x ∈ K, pt (lab C cup K x) = x) (h : Tops K pre T) :
    AllC (val C cup K pt) (C.lastC (pre.map (lab C cup K)) (T.map (lab C cup K))) := by
  induction T generalizing pre with
  | nil => exact allC_nil.2 trivial
  | cons t T ih =>
    have h1 := ih h.2.2.2
    rw [List.map_cons] at h1
    rw [List.map_cons, Cf.lastC, allC_append]
    refine ⟨?_, h1⟩
    simp only [allC_map, goodC_cons, goodC_nil, tru_not, G.tru_lt hpt, or_false]
    intro s hs h2
    obtain ⟨m1, l1⟩ := of_occ hpt h2.2.1
    have h3 := h2.2.2
    rw [hpt t h.1] at h3
    have h4 := (List.mem_filter.1 hs).2
    rw [← l1] at h4
    have h5 : lab C cup K (pt s) ∈ lab C cup K t :: pre.map (lab C cup K) := List.mem_cons_of_mem _ (List.mem_map_of_mem (h.2.1 _ m1 h3))
    simp [h5] at h4

/-- **The unit clauses hold.** -/
theorem units_ok (hpt : ∀ x ∈ K, pt (lab C cup K x) = x) (h : Tops K [] T) : AllC (val C cup K pt) (C.units (T.map (lab C cup K))) := by
  unfold Cf.units
  simp only [allC_append, allC_map, goodC_cons, goodC_nil, tru_pos, tru_neg, val, or_false]
  refine ⟨⟨fun s hs => ?_, fun s hs h1 => ?_⟩, G.last_ok (pre := []) hpt h⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    exact ⟨t, h.mem t ht, rfl⟩
  · have h2 := (List.mem_filter.1 hs).2
    rw [G.not_hole' h h1] at h2
    exact Bool.false_ne_true h2

theorem orderly_ok (h : Tops K pre T) : Cf.orderly (T.map (lab C cup K)) = true := by
  induction T generalizing pre with
  | nil => rfl
  | cons t T ih =>
    rw [List.map_cons, Cf.orderly, ih h.2.2.2, Bool.and_true, List.all_eq_true]
    intro s hs
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
    rw [G.not_le (h.2.2.2.mem y hy) h.1 (h.2.2.2.lt y hy t List.mem_cons_self)]
    rfl

/-- The number of taken labels in a row is at most the number of labels that are no holes. -/
theorem num_le_free (h : Tops K [] T) (L : List St) :
    num C cup K true L ≤ (L.filter fun s => !Cf.holeIn [] (T.map (lab C cup K)) s).length := by
  classical
  unfold num
  rw [← List.countP_eq_length_filter]
  refine List.countP_mono_left fun s _ hs => ?_
  rw [decide_eq_true_eq] at hs
  rw [G.not_hole' h (hs.2 rfl)]
  rfl

/-- **The labels of the last points pass the test.** -/
theorem good_of_tops (Q : Rows C cup K) (hK : #K = C.n) (h1 : 1 ≤ C.ca) (h : Tops K [] T) : C.good (T.map (lab C cup K)) = true := by
  classical
  have two := Q.two
  have ne : K.Nonempty := card_pos.1 (by omega)
  unfold Cf.good
  rw [G.orderly_ok h, Bool.true_and, Bool.and_eq_true]
  constructor
  · rw [List.all_eq_true]
    intro s hs
    have : Occ C cup K s := by
      rcases List.mem_cons.1 hs with rfl | hs
      · exact occ_zero ne
      rcases List.mem_cons.1 hs with rfl | hs
      · exact occ_one two h1
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      exact ⟨t, h.mem t ht, rfl⟩
    rw [G.not_hole' h this]
    rfl
  · have t : (C.states.filter fun _ => true) = C.states := List.filter_eq_self.2 fun _ _ => rfl
    have a0 := G.card_le_num fun _ => true
    rw [t] at a0
    simp only [filter_true] at a0
    unfold Cf.room
    simp only [Bool.and_eq_true, Nat.ble_eq]
    refine ⟨by have := G.num_le_free h C.states; omega, ?_⟩
    cases hr : C.row with
    | none => rfl
    | some R =>
      obtain ⟨r1, r2, r3, r4, _⟩ := Q.row R hr
      -- the points of a row and of its opposite are all points
      have key : ∀ p q : St → Bool, (∀ x, p (lab C cup K x) = true ∨ q (lab C cup K x) = true) →
          C.n ≤ num C cup K true (C.states.filter p) + num C cup K true (C.states.filter q) := fun p q hpq => by
        have e1 := G.card_le_num p
        have e2 := G.card_le_num q
        have e3 : #K ≤ #(K.filter fun x => p (lab C cup K x) = true) + #(K.filter fun x => q (lab C cup K x) = true) := by
          refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
          rw [mem_union, mem_filter, mem_filter]
          exact (hpq x).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩
        omega
      have k1 : C.n ≤ num C cup K true C.rowA + num C cup K true C.rowE := key _ _ fun x => by
        have := G.ht_le (a := 1) (x := x)
        rw [G.h_lab le_rfl, Nat.blt_eq, beq_iff_eq]
        omega
      have k2 : C.n ≤ num C cup K true C.rowB + num C cup K true C.rowC := key _ _ fun x => by
        rw [Nat.ble_eq, Nat.ble_eq]
        omega
      simp only [Bool.and_eq_true, Nat.ble_eq]
      exact ⟨k1.trans (add_le_add (le_min (G.num_le_free h _) r1) (le_min (G.num_le_free h _) r4)),
        k2.trans (add_le_add (le_min (G.num_le_free h _) r2) (le_min (G.num_le_free h _) r3))⟩

theorem mem_kids (Q : Rows C cup K) (hK : #K = C.n) (h1 : 1 ≤ C.ca) (h : Tops K [] (T ++ [x])) :
    (T ++ [x]).map (lab C cup K) ∈ C.kids (T.map (lab C cup K)) := by
  unfold Cf.kids
  refine List.mem_filter.2 ⟨List.mem_map.2 ⟨lab C cup K x, G.lab_mem x, by rw [List.map_append]; rfl⟩, G.good_of_tops Q hK h1 h⟩

/-- **A refuted piece doesn't contain the labels of the last points.** -/
theorem not_closed (Q : Rows C cup K) (hK : #K = C.n) (h1 : 1 ≤ C.ca) {X : List St} (hX : C.Closed X) :
    ∀ T : List P, Tops K [] T → T.map (lab C cup K) ≠ X := by
  induction hX with
  | run h =>
    rintro T hT rfl
    obtain ⟨pt, hpt⟩ := exists_pt G (card_pos.1 (by have := Q.two; omega))
    exact not_unsatC (allC_append.2 ⟨base_ok G hpt Q h1, G.units_ok hpt hT⟩) h
  | cut hn _ ih =>
    rintro T hT rfl
    rw [List.length_map] at hn
    obtain ⟨x, hx⟩ := hT.exists_snoc (by omega)
    refine ih _ ?_ _ hx rfl
    exact G.mem_kids Q hK h1 hx

end Pic

end Heptagon.Own

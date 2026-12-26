module

public import Heptagon.Own.Sound

/-!
# The counters, and the whole formula

`rows_of_card`: the numbers of points in the rows give the numbers of labels. `base_ok`: every clause of `Cf.base` holds.
-/

@[expose] public section

open Finset

namespace Heptagon.Own

open FourCap Cover22 Heptagon.Cnf

variable {P : Type} [LinearOrder P] {C : Cf} {cup : P → P → P → Prop} {K : Finset P} {pt : St → P} {b : Bool} {L : List St} {r i j m : ℕ}

theorem num_take_le : num C cup K b (L.take i) ≤ i := by
  unfold num
  exact List.countP_le_length.trans (List.length_take_le _ _)

theorem num_mono : num C cup K b (L.take i) ≤ num C cup K b L := by
  unfold num
  exact (List.take_sublist _ _).countP_le

theorem num_succ (hi : i < L.length) :
    (Occ C cup K (L.getD i []) ↔ b = true) ∧ num C cup K b (L.take (i + 1)) = num C cup K b (L.take i) + 1 ∨
      ¬ (Occ C cup K (L.getD i []) ↔ b = true) ∧ num C cup K b (L.take (i + 1)) = num C cup K b (L.take i) := by
  classical
  have h1 : L.getD i [] = L[i] := by simp [List.getD_eq_getElem?_getD, hi]
  unfold num
  rw [h1, List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  by_cases h : (Occ C cup K L[i] ↔ b = true)
  · exact Or.inl ⟨h, by simp only [h, decide_true, ite_true]⟩
  · exact Or.inr ⟨h, by simp only [h, decide_false, Bool.false_eq_true, ite_false, add_zero]⟩

theorem tru_cnt (hL : C.list r = (b, L)) : Tru (val C cup K pt) (Cf.cntL r i j) ↔ j ≤ num C cup K b (L.take i) := by
  unfold Cf.cntL
  split_ifs with h0 h1
  · exact iff_of_true trivial (by omega)
  · have := num_take_le (C := C) (cup := cup) (K := K) (b := b) (L := L) (i := i)
    exact iff_of_false id (by omega)
  · simp only [tru_pos, val, hL]

theorem count_ok (hL : C.list r = (b, L)) (h : num C cup K b L ≤ m) : AllC (val C cup K pt) (Cf.countC r b L m) := by
  unfold Cf.countC
  simp only [allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, tru_col, tru_pos, tru_cnt hL, or_false, and_true]
  intro i hi
  have h1 := num_succ (C := C) (cup := cup) (K := K) (b := b) (List.mem_range.1 hi)
  have h2 := (num_mono (C := C) (cup := cup) (K := K) (b := b) (L := L) (i := i + 1)).trans h
  simp only [val]
  refine ⟨?_, fun j _ => ⟨?_, ?_⟩⟩
  · by_contra! h3
    rcases h1 with h1 | h1
    · omega
    · exact h1.1 h3.1
  · by_contra! h3
    rcases h1 with h1 | h1
    · omega
    · exact h1.1 h3.1
  · by_contra! h3
    omega

theorem list_ok (R : Rows C cup K) : AllC (val C cup K pt) C.sizeC := by
  unfold Cf.sizeC
  rw [allC_append]
  refine ⟨count_ok (r := 0) rfl R.size, ?_⟩
  cases h : C.row with
  | none => exact allC_nil.2 trivial
  | some n =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := R.row n h
    simp only [allC_append]
    exact ⟨⟨⟨⟨count_ok (r := 1) rfl h1, count_ok (r := 2) rfl h2⟩, count_ok (r := 3) rfl h3⟩, count_ok (r := 4) rfl h4⟩, count_ok (r := 5) rfl h5⟩

/-! ### Points and labels -/

theorem Pic.occ_mem (G : Pic C cup K) {s : St} (h : Occ C cup K s) : s ∈ C.states := by
  obtain ⟨x, _, rfl⟩ := h
  exact G.lab_mem x

/-- The labels of `n` points are at least `n` of the taken labels. -/
theorem Pic.card_le_num (G : Pic C cup K) (p : St → Bool) :
    #(K.filter fun x => p (lab C cup K x) = true) ≤ num C cup K true (C.states.filter p) := by
  classical
  unfold num
  rw [List.countP_eq_length_filter]
  refine le_trans ?_ (List.toFinset_card_le _)
  refine card_le_card_of_injOn (lab C cup K) (fun x hx => ?_) fun x hx y hy h => ?_
  · obtain ⟨hx, hp⟩ := mem_filter.1 hx
    simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, iff_true]
    exact ⟨⟨G.lab_mem x, hp⟩, x, hx, rfl⟩
  · exact G.lab_inj (mem_filter.1 hx).1 (mem_filter.1 hy).1 h

theorem num_le_card (hn : C.states.Nodup) (p : St → Bool) :
    num C cup K true (C.states.filter p) ≤ #(K.filter fun x => p (lab C cup K x) = true) := by
  classical
  unfold num
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((hn.filter _).filter _)]
  refine le_trans (card_le_card (t := (K.filter fun x => p (lab C cup K x) = true).image (lab C cup K)) fun s hs => ?_) card_image_le
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, iff_true] at hs
  obtain ⟨⟨_, hp⟩, x, hx, rfl⟩ := hs
  exact mem_image_of_mem _ (mem_filter.2 ⟨hx, hp⟩)

theorem num_not : num C cup K false L + num C cup K true L = L.length := by
  classical
  unfold num
  rw [List.length_eq_countP_add_countP (fun s => decide (Occ C cup K s ↔ false = true))]
  congr 1
  refine List.countP_congr fun s _ => ?_
  by_cases h : Occ C cup K s <;> simp [h]

/-- The numbers of points in the rows give the numbers of labels. -/
theorem rows_of_card (G : Pic C cup K) (hn : C.states.Nodup) (h2 : 2 ≤ #K) (hK : #K = C.n)
    (h : ∀ R, C.row = some R → #(K.filter fun x => ht cup K 1 x < C.cb) ≤ R ∧ #(K.filter fun x => 1 ≤ ht cup K C.ca x) ≤ R ∧
      #(K.filter fun x => ht cup K C.ca x = 0) ≤ R ∧ #(K.filter fun x => ht cup K 1 x = C.cb) ≤ R) (h1 : 1 ≤ C.ca) : Rows C cup K := by
  classical
  have e : ∀ p : St → Bool, ∀ q : P → Prop, ∀ [DecidablePred q], (∀ x, p (lab C cup K x) = true ↔ q x) → ∀ R, #(K.filter q) ≤ R →
      num C cup K true (C.states.filter p) ≤ R := fun p q _ hpq R hR =>
    (num_le_card hn p).trans ((card_le_card fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (hpq x).1 (mem_filter.1 hx).2⟩).trans hR)
  have t : (C.states.filter fun _ => true) = C.states := List.filter_eq_self.2 fun _ _ => rfl
  refine ⟨?_, fun R hR => ?_, h2⟩
  · have h3 := num_not (C := C) (cup := cup) (K := K) (L := C.states)
    have h4 := G.card_le_num fun _ => true
    rw [t] at h4
    simp only [filter_true] at h4
    omega
  · obtain ⟨a1, a2, a3, a4⟩ := h R hR
    refine ⟨e _ _ (fun x => ?_) R a1, e _ _ (fun x => ?_) R a2, e _ _ (fun x => ?_) R a3, e _ _ (fun x => ?_) R a4, ?_⟩
    · rw [G.h_lab le_rfl, Nat.blt_eq]
    · rw [G.h_lab h1, Nat.ble_eq]
    · rw [G.h_lab h1, Nat.ble_eq, Nat.le_zero]
    · rw [G.h_lab le_rfl, beq_iff_eq]
    · have h4 := num_le_card (cup := cup) (K := K) hn fun _ => true
      rw [t] at h4
      simp only [filter_true] at h4
      omega

/-! ### The first two points -/

theorem occ_zero (h : K.Nonempty) : Occ C cup K C.zero := by
  obtain ⟨x, hx, hx'⟩ := exists_first h
  refine ⟨x, hx, ?_⟩
  unfold lab Cf.zero
  refine List.eq_replicate_iff.2 ⟨by simp, fun k hk => ?_⟩
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hk
  by_contra h0
  obtain ⟨w, hw, h1, _⟩ := ht_spec (Nat.one_le_iff_ne_zero.2 h0)
  exact absurd (R_mem ((Nat.succ_le_succ (Nat.zero_le a)).trans h1)).2.2 (not_lt.2 (hx' w hw))

theorem occ_one (h : 2 ≤ #K) (h1 : 1 ≤ C.ca) : Occ C cup K C.one := by
  obtain ⟨x, hx, hx'⟩ := exists_first (card_pos.1 (by omega : 0 < #K))
  obtain ⟨y, hy, hy'⟩ := exists_first (card_pos.1 (by rw [card_erase_of_mem hx]; omega : 0 < #(K.erase x)))
  have hyK := mem_of_mem_erase hy
  have hxy : x < y := lt_of_le_of_ne (hx' y hyK) (ne_of_mem_erase hy).symm
  -- the only edge into `y` starts at `x`, and no chain is longer
  have e1 : ∀ w ∈ K, w < y → w = x := fun w hw hwy => by
    by_contra hne
    exact absurd hwy (not_lt.2 (hy' w (mem_erase.2 ⟨hne, hw⟩)))
  have e2 : ∀ u, R cup K u x y = 1 := fun u => by
    refine le_antisymm ?_ (one_le_R hx hyK hxy)
    by_contra! h2
    obtain ⟨w, hw, hwx, _⟩ := Pic.R_pred (u := u) h2
    exact absurd hwx (not_lt.2 (hx' w hw))
  have e3 : ht cup K 1 y = 1 := by
    refine le_antisymm (Finset.sup_le fun w hw => ?_) ?_
    · obtain ⟨hw, h3⟩ := mem_filter.1 hw
      rw [e1 w hw (R_mem h3).2.2, e2]
    · exact (e2 true).ge.trans (le_ht hx (e2 false).ge)
  have e4 : ∀ a, 2 ≤ a → ht cup K a y = 0 := fun a ha => by
    by_contra h0
    obtain ⟨w, hw, h3, _⟩ := ht_spec (Nat.one_le_iff_ne_zero.2 h0)
    rw [e1 w hw (R_mem ((by omega : 1 ≤ a).trans h3)).2.2, e2] at h3
    omega
  refine ⟨y, hyK, ?_⟩
  unfold lab Cf.one
  obtain ⟨k, hk⟩ : ∃ k, C.ca = k + 1 := ⟨C.ca - 1, by omega⟩
  rw [hk, List.range_succ_eq_map, List.map_cons, zero_add, e3, Nat.add_sub_cancel, List.map_map]
  congr 1
  refine List.eq_replicate_iff.2 ⟨by simp, fun i hi => ?_⟩
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hi
  exact e4 _ (by simp)

/-- **Every clause holds.** -/
theorem base_ok (G : Pic C cup K) (hpt : ∀ x ∈ K, pt (lab C cup K x) = x) (Q : Rows C cup K) (h1 : 1 ≤ C.ca) : AllC (val C cup K pt) C.base := by
  unfold Cf.base
  simp only [allC_append, allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, or_false, and_true, tru_pos, val]
  exact ⟨⟨⟨⟨occ_zero (card_pos.1 (by have := Q.two; omega)), occ_one Q.two h1⟩, fun t _ => G.corner_ok hpt⟩,
    fun s _ t _ => ⟨⟨G.order_ok hpt, G.label_ok hpt⟩, G.turn_ok hpt⟩⟩, list_ok Q⟩

/-- Every label has its point. -/
theorem exists_pt (G : Pic C cup K) (h : K.Nonempty) : ∃ pt : St → P, ∀ x ∈ K, pt (lab C cup K x) = x := by
  classical
  obtain ⟨x0, _⟩ := h
  refine ⟨fun s => if h : ∃ x ∈ K, lab C cup K x = s then h.choose else x0, fun x hx => ?_⟩
  have h : ∃ y ∈ K, lab C cup K y = lab C cup K x := ⟨x, hx, rfl⟩
  simp only [h, dite_eq_left]
  exact G.lab_inj h.choose_spec.1 hx h.choose_spec.2

end Heptagon.Own

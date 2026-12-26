module

public import Heptagon.UZ.Sound

/-!
# The pieces of the formula give `NoSplit`

`noSplit_of_pieces`: if every piece of `base u z` is unsatisfiable, there is no set of the class with `u` points that end no chain of five points and `z` others that
start none.
-/

@[expose] public section

open Finset

namespace Heptagon.UZ

open FourCap Cover22 Heptagon.Cnf LastLow Chain43
open Heptagon.Own (St R ht R_mem one_le_R R_neg)

variable {P : Type} [LinearOrder P] {cup : P → P → P → Prop} {K U Z : Finset P} {pt : Nm → P} {b : Bool} {L : List Nm} {r i j m : ℕ}

/-! ### Counters -/

theorem num_succ (hi : i < L.length) :
    (Occ cup K U (L.getD i (false, [])) ↔ b = true) ∧ num cup K U b (L.take (i + 1)) = num cup K U b (L.take i) + 1 ∨
      ¬ (Occ cup K U (L.getD i (false, [])) ↔ b = true) ∧ num cup K U b (L.take (i + 1)) = num cup K U b (L.take i) := by
  classical
  have h1 : L.getD i (false, []) = L[i] := by simp [List.getD_eq_getElem?_getD, hi]
  unfold num
  rw [h1, List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  by_cases h : (Occ cup K U L[i] ↔ b = true)
  · exact Or.inl ⟨h, by simp only [h, decide_true, ite_true]⟩
  · exact Or.inr ⟨h, by simp only [h, decide_false, Bool.false_eq_true, ite_false, add_zero]⟩

theorem num_take_le : num cup K U b (L.take i) ≤ i := by
  unfold num
  exact List.countP_le_length.trans (List.length_take_le _ _)

theorem tru_cnt (hL : list r = (b, L)) : Tru (val cup K U pt) (cntL r i j) ↔ j ≤ num cup K U b (L.take i) := by
  unfold cntL
  split_ifs with h0 h1
  · exact iff_of_true trivial (by omega)
  · have := num_take_le (cup := cup) (K := K) (U := U) (b := b) (L := L) (i := i)
    exact iff_of_false id (by omega)
  · simp only [tru_pos, val, hL]

theorem count_ok (hL : list r = (b, L)) (h : m ≤ num cup K U b L) : AllC (val cup K U pt) (countC r b L m) := by
  unfold countC
  split_ifs with h0
  · exact allC_nil.2 trivial
  simp only [allC_append, allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, tru_col, tru_pos, tru_cnt hL, or_false, and_true, List.take_length]
  refine ⟨fun i hi j _ => ?_, h⟩
  have h1 := num_succ (cup := cup) (K := K) (U := U) (b := b) (List.mem_range.1 hi)
  simp only [val]
  constructor
  · by_contra! h3
    rcases h1 with h1 | h1
    · exact absurd h1.1 (by tauto)
    · omega
  · by_contra! h3
    omega

theorem num_not : num cup K U false L + num cup K U true L = L.length := by
  classical
  unfold num
  rw [List.length_eq_countP_add_countP (fun s => decide (Occ cup K U s ↔ false = true))]
  congr 1
  refine List.countP_congr fun s _ => ?_
  by_cases h : Occ cup K U s <;> simp [h]

theorem states_nodup : states.Nodup := by decide +kernel

theorem names_nodup : names.Nodup := by decide +kernel

/-- The names of the points of `S` are the names of `L` that occur. -/
theorem num_eq (D : Two cup K U Z) (hn : L.Nodup) {S : Finset P} (hS : S ⊆ K) (h : ∀ x ∈ K, nm cup K U x ∈ L ↔ x ∈ S) : num cup K U true L = #S := by
  classical
  unfold num
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hn.filter _)]
  rw [← card_image_of_injOn (s := S) (f := nm cup K U) fun x hx y hy h => D.inj (hS hx) (hS hy) h]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, iff_true, mem_image]
  constructor
  · rintro ⟨h1, x, hx, rfl⟩
    exact ⟨x, (h x hx).1 h1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(h x (hS hx)).2 hx, x, hS hx, rfl⟩

theorem mem_low (D : Two cup K U Z) {x : P} : nm cup K U x ∈ states.map (Prod.mk false) ↔ x ∈ U := by
  unfold nm
  rw [List.mem_map]
  split_ifs with h
  · exact iff_of_true ⟨_, lab_mem D.low h, rfl⟩ h
  · exact iff_of_false (fun ⟨_, _, h'⟩ => absurd (congrArg Prod.fst h') (by simp)) h

theorem mem_high (D : Two cup K U Z) {x : P} (hx : x ∈ K) : nm cup K U x ∈ states.map (Prod.mk true) ↔ x ∈ Z := by
  unfold nm
  rw [List.mem_map]
  split_ifs with h
  · exact iff_of_false (fun ⟨_, _, h'⟩ => absurd (congrArg Prod.fst h') (by simp)) fun h' => D.dis x h' h
  · exact iff_of_true ⟨_, lab_mem (P := Pᵒᵈ) D.high (D.cover x hx h), rfl⟩ (D.cover x hx h)

theorem size_ok (D : Two cup K U Z) (hpt : ∀ x ∈ K, pt (nm cup K U x) = x) : AllC (val cup K U pt) (sizeC #U #Z) := by
  classical
  have hf : ∀ b : Bool, (states.map (Prod.mk b)).Nodup := fun b => states_nodup.map fun _ _ h => congrArg Prod.snd h
  have hl : ∀ b : Bool, (states.map (Prod.mk b)).length = 20 := fun b => by rw [List.length_map]; decide +kernel
  have e0 := num_eq D (hf false) D.low.sub fun x _ => mem_low D
  have e1 := num_eq D (hf true) (S := Z) D.high.sub fun x hx => mem_high D hx
  have e2 := num_eq D names_nodup (S := K) (Subset.refl _) fun x hx => iff_of_true (D.nm_mem hpt hx) hx
  have e3 : #U + #Z ≤ #K := by
    rw [← card_union_of_disjoint (disjoint_right.2 D.dis)]
    exact card_le_card (union_subset D.low.sub D.high.sub)
  have n0 := num_not (cup := cup) (K := K) (U := U) (L := states.map (Prod.mk false))
  have n1 := num_not (cup := cup) (K := K) (U := U) (L := states.map (Prod.mk true))
  rw [hl] at n0 n1
  unfold sizeC
  simp only [allC_append]
  exact ⟨⟨⟨⟨count_ok (r := 0) rfl e0.ge, count_ok (r := 1) rfl e1.ge⟩, count_ok (r := 2) rfl (by change _ ≤ num cup K U true names; omega)⟩,
    count_ok (r := 3) rfl (by change _ ≤ num cup K U false (states.map (Prod.mk false)); omega)⟩,
    count_ok (r := 4) rfl (by change _ ≤ num cup K U false (states.map (Prod.mk true)); omega)⟩

/-- **Every clause holds.** -/
theorem base_ok (D : Two cup K U Z) (hpt : ∀ x ∈ K, pt (nm cup K U x) = x) : AllC (val cup K U pt) (base #U #Z) := by
  unfold base
  simp only [allC_append, allC_flatMap]
  exact ⟨⟨fun l _ => D.corner_ok hpt, fun i _ j _ => ⟨⟨⟨D.order_ok hpt, D.rank_ok hpt⟩, D.label_ok hpt⟩, D.turn_ok hpt⟩⟩, size_ok D hpt⟩

/-! ### Pieces -/

open scoped Classical in
/-- The end labels that do not occur. -/
noncomputable def missing (cup : P → P → P → Prop) (K U : Finset P) : List St := states.filter fun s => decide (¬ Occ cup K U (false, s))

theorem units_ok : AllC (val cup K U pt) (units (missing cup K U)) := by
  classical
  unfold units
  rw [allC_map]
  intro s hs
  by_cases h : Occ cup K U (false, s)
  · have h1 : (missing cup K U).contains s = false := by simp [missing, h]
    simp only [h1, Bool.false_eq_true, ite_false, goodC_cons, tru_pos, val]
    exact .inl h
  · have h1 : (missing cup K U).contains s = true := by simp [missing, h, hs]
    simp only [h1, ite_true, goodC_cons, tru_neg, val]
    exact .inl h

theorem missing_length (D : Two cup K U Z) : (missing cup K U).length = 20 - #U := by
  classical
  have hl : (states.map (Prod.mk false)).length = 20 := by rw [List.length_map]; decide +kernel
  have h := num_not (cup := cup) (K := K) (U := U) (L := states.map (Prod.mk false))
  rw [num_eq D (states_nodup.map fun _ _ h => congrArg Prod.snd h) D.low.sub fun x _ => mem_low D, hl] at h
  have h1 : num cup K U false (states.map (Prod.mk false)) = (missing cup K U).length := by
    unfold num missing
    rw [List.countP_map, ← List.countP_eq_length_filter]
    refine List.countP_congr fun s _ => ?_
    simp
  omega

theorem occ_iff {s : St} : Occ cup K U (false, s) ↔ ∃ x ∈ K, x ∈ U ∧ lbl cup K x = s := by
  unfold Occ nm
  refine exists_congr fun x => and_congr_right fun _ => ?_
  split_ifs with h
  · simp [h]
  · simp [h]

theorem tr_ok : ∀ s ∈ states, s.tr 3 ∈ states ∧ (s.tr 3).tr 3 = s := by decide +kernel

/-- Exchange of cups and caps. -/
theorem Two.neg (D : Two cup K U Z) (G : Cls cup K) : Two (FourCap.neg cup) K U Z where
  low := ⟨⟨G.neg.rule, G.neg.cups, G.neg.caps, G.neg.seven⟩, D.low.sub, fun u y hy x => by rw [R_neg]; exact D.low.low _ y hy x⟩
  high := ⟨⟨G.neg.rev.rule, G.neg.rev.cups, G.neg.rev.caps, G.neg.rev.seven⟩, D.high.sub, fun u y hy x =>
    (R_neg (P := Pᵒᵈ) (cup := Heptagon.rev cup) (K := K) u).le.trans (D.high.low _ y hy x)⟩
  cover := D.cover
  dis := D.dis
  seven := G.neg.seven

theorem missing_neg (D : Two cup K U Z) (D' : Two (FourCap.neg cup) K U Z) : missing (FourCap.neg cup) K U = flip (missing cup K U) := by
  classical
  unfold flip
  conv_lhs => unfold missing
  refine List.filter_congr fun s hs => ?_
  obtain ⟨h1, h2⟩ := tr_ok s hs
  rw [Bool.eq_iff_iff, List.contains_iff_mem]
  unfold missing
  rw [List.mem_filter, decide_eq_true_eq, decide_eq_true_eq, and_iff_right h1, not_iff_not, occ_iff, occ_iff]
  refine exists_congr fun x => and_congr_right fun _ => and_congr_right fun hx => ?_
  rw [lab_neg D'.low hx]
  constructor
  · intro h; rw [← h, (tr_ok _ (lab_mem D.low hx)).2]
  · intro h; rw [h, h2]

theorem Two.false_of_first (D : Two cup K U Z) (h : ∀ M ∈ pieces #U, Unsat (base #U #Z ++ units M)) (hne : K.Nonempty)
    (hf : first (missing cup K U) = true) : False := by
  obtain ⟨pt, hpt⟩ := D.exists_pt hne
  refine not_unsatC (allC_append.2 ⟨base_ok D hpt, units_ok⟩) (h _ ?_)
  unfold pieces
  refine List.mem_filter.2 ⟨List.mem_sublistsLen.2 ⟨?_, missing_length D⟩, hf⟩
  exact List.filter_sublist

/-- **If all pieces are unsatisfiable, there is no set with `u` points of the first kind and `z` of the second.** -/
theorem noSplit_of_pieces {u z : ℕ} (hu : 1 ≤ u) (h : ∀ M ∈ pieces u, Unsat (base u z ++ units M)) : NoSplit u z := by
  classical
  rintro P _ cup U Z hd G hU hZ rfl rfl
  have D : Two cup (U ∪ Z) U Z := by
    refine ⟨⟨⟨G.rule, G.cups, G.caps, G.seven⟩, subset_union_left, fun u y hy x => ?_⟩,
      ⟨⟨G.rev.rule, G.rev.cups, G.rev.caps, G.rev.seven⟩, subset_union_right (s₁ := U), fun u y hy x => ?_⟩, fun x hx h => (mem_union.1 hx).resolve_left h,
      fun x h1 h2 => disjoint_left.1 hd h2 h1, G.seven⟩
    · by_contra! h1
      obtain ⟨A, h2⟩ := exists_chain (b := 3) h1
      exact hU y hy u ⟨A, h2⟩
    · by_contra! h1
      obtain ⟨A, h2⟩ := exists_chain (P := Pᵒᵈ) (b := 3) h1
      exact hZ y hy u (ends_rev.1 ⟨A, h2⟩)
  have hne : (U ∪ Z).Nonempty := (card_pos.1 hu).mono subset_union_left
  have D' := D.neg G
  by_cases h1 : first (missing cup (U ∪ Z) U) = true
  · exact D.false_of_first h hne h1
  refine D'.false_of_first h hne ?_
  by_contra h2
  have e : flip (missing (FourCap.neg cup) (U ∪ Z) U) = missing cup (U ∪ Z) U := by
    have h3 := missing_neg D' (by rw [Own.neg_neg']; exact D)
    rw [Own.neg_neg'] at h3
    exact h3.symm
  unfold first at h1 h2
  rw [Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq] at h1 h2
  rw [e, missing_neg D D'] at h2
  exact List.lt_asymm h1 h2

end Heptagon.UZ

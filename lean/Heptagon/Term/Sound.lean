module

public import Heptagon.Term.Formula
public import Heptagon.Term.Limits
public import Heptagon.LastLow

/-!
# Every clause of `Term.base` holds

`Sit cup T X pt`: the points `X`, whose last one is `y`, and four more points after them, such that `y` and the four are a cup; `T` is the whole set. `pt` gives the point with a name.
Labels are those of `Heptagon.Own`, taken in `X`; signs, ranks of edges and polygons are taken in `T`. All points of `T` before a point of `X` lie in `X`, so an edge inside `X` has
the same ranks in both (`R_eq`). `val`: the meaning of the variables.
-/

@[expose] public section

open Finset

namespace Heptagon.Term

open FourCap Cover22 Heptagon.Cnf Heptagon.Own

variable {P : Type} [LinearOrder P]

section Defs

variable (cup : P → P → P → Prop) (T X : Finset P) (pt : St → P)

/-- The situation. -/
structure Sit : Prop where
  pic : Pic box cup T
  sub : X ⊆ T
  tail : ∀ i < 4, pt (q i) ∈ T
  lt01 : pt (q 0) < pt (q 1)
  lt12 : pt (q 1) < pt (q 2)
  lt23 : pt (q 2) < pt (q 3)
  after : ∀ x ∈ X, x < pt (q 0)
  only : ∀ w ∈ T, w ∈ X ∨ pt (q 0) ≤ w
  pts : ∀ x ∈ X, pt (Own.lab box cup X x) = x
  mem : ∀ x ∈ X, Own.lab box cup X x ∈ states
  cup0 : ∃ y ∈ X, (∀ x ∈ X, x ≤ y) ∧ cup y (pt (q 0)) (pt (q 1))
  cup1 : cup (pt (q 0)) (pt (q 1)) (pt (q 2))
  cup2 : cup (pt (q 1)) (pt (q 2)) (pt (q 3))

/-- The name `s` is taken: by a point of `X` or by one of the four points. -/
def On (s : St) : Prop := isTail s = true ∨ Occ box cup X s

/-- The point with the name `s` is before the point with the name `t`. -/
def Lt (s t : St) : Prop := On cup X s ∧ On cup X t ∧ pt s < pt t

/-- The meaning of the variables. -/
def val : Va → Prop
  | .occ s => On cup X s
  | .lt s t => Lt cup X pt s t
  | .inc u s t k => Lt cup X pt s t ∧ k ≤ R cup T u (pt s) (pt t)
  | .cor s t a => Lt cup X pt s t ∧ a ≤ R cup T false (pt s) (pt t) ∧ t.h a ≤ R cup T true (pt s) (pt t)
  | .sg x y z => sgn cup (pt x) (pt y) (pt z)
  | .ch u m x y z => On cup X y ∧ On cup X z ∧ Ch (col cup u) T m (pt x) (pt y) (pt z)
  | .cupTo m s t => Cc cup T m (pt s) (pt t)
  | .cnt r i j => j ≤ num box cup X (list r).1 ((list r).2.take i)

end Defs

variable {cup : P → P → P → Prop} {T X : Finset P} {pt : St → P} {s t x y z w : St} {u : Bool} {k a : ℕ}

theorem isTail_iff : isTail s = true ↔ s = q 0 ∨ s = q 1 ∨ s = q 2 ∨ s = q 3 := by
  simp [isTail, tails]

theorem not_tail (h : s.length = 4) : isTail s = false := by
  rw [← Bool.not_eq_true, isTail_iff]
  rintro (rfl | rfl | rfl | rfl) <;> simp [q] at h

theorem lab_tail (x : P) : isTail (Own.lab box cup X x) = false := not_tail (by simp [Own.lab, box])

theorem states_tail (h : s ∈ states) : isTail s = false :=
  not_tail (mem_desc.1 (of_mem_states (List.mem_filter.1 h).1)).1

theorem Occ.tail (h : Occ box cup X s) : isTail s = false := by
  obtain ⟨x, _, rfl⟩ := h
  exact lab_tail x

theorem On.occ (h : On cup X s) (hs : isTail s = false) : Occ box cup X s := h.resolve_left (by simp [hs])

theorem tru_occ : Tru (val cup T X pt) (occL s) ↔ On cup X s := by
  unfold occL
  split_ifs with h
  · exact iff_of_true trivial (.inl h)
  · exact Iff.rfl

theorem tru_sg {i j k : St} : Tru (val cup T X pt) (sgL i j k) ↔ sgn cup (pt i) (pt j) (pt k) := by
  have s1 := fun a b c : P => sg_swap (cup := cup) a b c
  have s2 := fun a b c : P => sg_swap' (cup := cup) a b c
  unfold sgL
  split_ifs <;> simp only [tru_pos, val]
  · rw [s2]
  · rw [s1, s2]
  · rw [s1]
  · rw [s2, s1]
  · rw [s1, s2, s1]

namespace Sit

variable (H : Sit cup T X pt)

include H

/-! ### Ranks and labels in `X` and in `T` -/

theorem down {x w : P} (hx : x ∈ X) (hw : w ∈ T) (h : w ≤ x) : w ∈ X :=
  (H.only w hw).resolve_right fun h1 => absurd (h1.trans h) (not_le.2 (H.after x hx))

theorem picX : Pic box cup X :=
  ⟨H.pic.rule, noCup_mono H.pic.cups H.sub, noCap_mono H.pic.caps H.sub, noSeven_mono H.pic.seven H.sub⟩

theorem R_eq {x : P} (hx : x ∈ X) (w : P) : R cup X u w x = R cup T u w x := by
  classical
  have key : ∀ A B : Finset P, (∀ d ∈ A, d ≤ x → d ∈ B) → R cup A u w x ≤ R cup B u w x := fun A B hAB => by
    rcases Nat.eq_zero_or_pos (R cup A u w x) with h | h
    · omega
    · obtain ⟨S, hS, hc, hn, hT⟩ := rk_spec (c := col cup u) (Q := A) (x := w) (y := x) h
      exact le_rk ⟨S, fun d hd => hAB d (hS hd) (hT.le d hd), hc, hn, hT⟩
  exact le_antisymm (key _ _ fun d hd _ => H.sub hd) (key _ _ fun d hd h => H.down hx hd h)

theorem ht_eq {x : P} (hx : x ∈ X) (ha : 1 ≤ a) : ht cup X a x = ht cup T a x := by
  refine le_antisymm ?_ ?_
  · rcases Nat.eq_zero_or_pos (ht cup X a x) with h | h
    · omega
    · obtain ⟨w, hw, h1, h2⟩ := ht_spec h
      rw [H.R_eq hx] at h1 h2
      exact h2.ge.trans (le_ht (H.sub hw) h1)
  · rcases Nat.eq_zero_or_pos (ht cup T a x) with h | h
    · omega
    · obtain ⟨w, hw, h1, h2⟩ := ht_spec h
      have hw := H.down hx hw (R_mem (ha.trans h1)).2.2.le
      rw [← H.R_eq hx] at h1 h2
      exact h2.ge.trans (le_ht hw h1)

theorem of_occ (h : Occ box cup X s) : pt s ∈ X ∧ Own.lab box cup X (pt s) = s := by
  obtain ⟨x, hx, rfl⟩ := h
  rw [H.pts x hx]
  exact ⟨hx, rfl⟩

theorem ht_h (h : Occ box cup X s) (ha : 1 ≤ a) : s.h a = ht cup T a (pt s) := by
  obtain ⟨h1, h2⟩ := H.of_occ h
  rw [← H.ht_eq h1 ha, ← H.picX.h_lab ha, h2]

theorem tail_mem (h : isTail s = true) : pt s ∈ T ∧ pt (q 0) ≤ pt s := by
  have h1 := H.lt01
  have h2 := H.lt12
  have h3 := H.lt23
  rcases isTail_iff.1 h with rfl | rfl | rfl | rfl
  · exact ⟨H.tail 0 (by omega), le_rfl⟩
  · exact ⟨H.tail 1 (by omega), h1.le⟩
  · exact ⟨H.tail 2 (by omega), (h1.trans h2).le⟩
  · exact ⟨H.tail 3 (by omega), ((h1.trans h2).trans h3).le⟩

theorem on_mem (h : On cup X s) : pt s ∈ T := by
  rcases h with h | h
  · exact (H.tail_mem h).1
  · exact H.sub (H.of_occ h).1

theorem occ_lt_tail (h : Occ box cup X s) (h' : isTail t = true) : pt s < pt t := (H.after _ (H.of_occ h).1).trans_le (H.tail_mem h').2

theorem tail_lt (h : isTail s = true) (h' : isTail t = true) : pt s < pt t ↔ s.sum < t.sum := by
  have h1 := H.lt01
  have h2 := H.lt12
  have h3 := H.lt23
  have h4 := h1.trans h2
  have h5 := h2.trans h3
  have h6 := h1.trans h5
  rcases isTail_iff.1 h with rfl | rfl | rfl | rfl <;> rcases isTail_iff.1 h' with rfl | rfl | rfl | rfl <;>
    first
    | exact iff_of_true (by assumption) (by decide)
    | exact iff_of_false (lt_irrefl _) (by decide)
    | exact iff_of_false (lt_asymm (by assumption)) (by decide)

theorem pt_inj (hs : On cup X s) (ht : On cup X t) (h : pt s = pt t) : s = t := by
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · have h1 := H.tail_lt hs ht
    have h2 := H.tail_lt ht hs
    rw [h] at h1 h2
    simp only [lt_irrefl, false_iff, not_lt] at h1 h2
    rcases isTail_iff.1 hs with rfl | rfl | rfl | rfl <;> rcases isTail_iff.1 ht with rfl | rfl | rfl | rfl <;> simp [q] at h1 h2 ⊢
  · exact absurd h (H.occ_lt_tail ht hs).ne'
  · exact absurd h (H.occ_lt_tail hs ht).ne
  · rw [← (H.of_occ hs).2, ← (H.of_occ ht).2, h]

theorem may_of_lt (h : Lt cup X pt s t) : may s t = true := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold may
  cases ht : isTail t <;> cases hs : isTail s
  · obtain ⟨a1, a2⟩ := H.of_occ (h1.occ hs)
    obtain ⟨b1, b2⟩ := H.of_occ (h2.occ ht)
    have := H.picX.fe a1 b1 h3
    rw [a2, b2] at this
    simp [this]
  · exact absurd h3 (lt_asymm (H.occ_lt_tail (h2.occ ht) hs))
  · simp
  · simpa using (H.tail_lt hs ht).1 h3

/-! ### Truth of the literals -/

theorem tru_lt : Tru (val cup T X pt) (ltL s t) ↔ Lt cup X pt s t := by
  unfold ltL
  split_ifs with h h'
  · rw [tru_occ]
    refine ⟨fun h1 => ⟨h1, .inl h', ?_⟩, fun h1 => h1.1⟩
    cases hs : isTail s
    · exact H.occ_lt_tail (h1.occ hs) h'
    · exact (H.tail_lt hs h').2 (by simpa [may, h', hs] using h)
  · exact Iff.rfl
  · exact iff_of_false id fun h1 => h (H.may_of_lt h1)

theorem tru_rk (_ : 1 ≤ k) : Tru (val cup T X pt) (rkL u s t k) ↔ Lt cup X pt s t ∧ k ≤ R cup T u (pt s) (pt t) := by
  unfold rkL
  split_ifs with h1 h2 h3 h4
  · have e : ltL s t = occL s := by rw [ltL, ite_eq_left (Bool.and_eq_true _ _ ▸ h2).1, ite_eq_left h1]
    rw [← e, H.tru_lt]
    exact ⟨fun h => ⟨h, (Nat.le_of_ble_eq_true h3).trans (one_le_R (H.on_mem h.1) (H.on_mem h.2.1) h.2.2)⟩, fun h => h.1⟩
  · exact Iff.rfl
  · refine iff_of_false id fun h => h2 ?_
    have h5 : R cup T u (pt s) (pt t) ≤ 4 := by cases u <;> exact H.pic.R_le
    rw [Bool.and_eq_true]
    exact ⟨H.may_of_lt h.1, Nat.ble_eq_true_of_le (h.2.trans h5)⟩
  · refine iff_of_false id fun h => ?_
    have := H.may_of_lt h.1
    simp [may, h1, h4] at this
  · rw [Bool.not_eq_true] at h1 h4
    have main : ∀ h : Lt cup X pt s t, box.fe s t = true ∧ box.mn u s t ≤ R cup T u (pt s) (pt t) ∧ R cup T u (pt s) (pt t) ≤ box.mx u s t := fun h => by
      obtain ⟨a1, a2⟩ := H.of_occ (h.1.occ h4)
      obtain ⟨b1, b2⟩ := H.of_occ (h.2.1.occ h1)
      have c1 := H.picX.fe a1 b1 h.2.2
      have c2 := H.picX.mn_le (u := u) a1 b1 h.2.2
      have c3 := H.picX.le_mx (u := u) a1 b1 h.2.2
      rw [a2, b2] at c1 c2 c3
      rw [H.R_eq b1] at c2 c3
      exact ⟨c1, c2, c3⟩
    unfold Cf.rkL
    split_ifs with h5 h6
    · exact ⟨fun h => ⟨h, (Nat.le_of_ble_eq_true h6).trans (main h).2.1⟩, fun h => h.1⟩
    · exact Iff.rfl
    · refine iff_of_false id fun h => h5 ?_
      rw [Bool.and_eq_true]
      exact ⟨(main h.1).1, Nat.ble_eq_true_of_le (h.2.trans (main h.1).2.2)⟩

theorem tru_rk' : Tru (val cup T X pt) (rkL u s t (k + 1)) ↔ Lt cup X pt s t ∧ k + 1 ≤ R cup T u (pt s) (pt t) := H.tru_rk (by omega)

/-! ### The clause groups -/

theorem order_ok : AllC (val cup T X pt) (orderC s t) := by
  unfold orderC
  by_cases hst : s = t
  · rw [ite_eq_left hst]
    exact allC_nil.2 trivial
  rw [ite_eq_right hst]
  refine allC_append.2 ⟨?_, ?_⟩
  · simp only [allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, H.tru_lt, tru_occ, or_false, and_true]
    refine ⟨not_or_of_imp fun h => h.1, not_or_of_imp fun h => h.2.1, ?_, ?_⟩
    · by_contra! h
      exact lt_asymm h.1.2.2 h.2.2.2
    · by_contra! h
      obtain ⟨o1, o2, h3, h4⟩ := h
      rcases lt_trichotomy (pt s) (pt t) with h5 | h5 | h5
      · exact h3 ⟨o1, o2, h5⟩
      · exact hst (H.pt_inj o1 o2 h5)
      · exact h4 ⟨o2, o1, h5⟩
  · split_ifs
    swap
    · exact allC_nil.2 trivial
    simp only [allC_map, goodC_cons, goodC_nil, tru_not, H.tru_lt, or_false]
    intro r _
    by_contra! h
    exact h.2.2 ⟨h.1.1, h.2.1.2.1, h.1.2.2.trans h.2.1.2.2⟩

theorem rank_ok : AllC (val cup T X pt) (rankC s t) := by
  unfold rankC
  simp only [allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, H.tru_lt, H.tru_rk', or_false, and_true]
  exact fun u _ k _ => ⟨not_or_of_imp fun h => h.1, not_or_of_imp fun h => ⟨h.1, by omega⟩⟩

theorem label_ok : AllC (val cup T X pt) (labelC s t) := by
  unfold labelC
  split_ifs with h1
  · exact allC_nil.2 trivial
  rw [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true] at h1
  simp only [allC_flatMap, allC_cons, goodC_cons, goodC_nil, tru_not, H.tru_rk', or_false]
  refine fun a _ => ⟨?_, ?_⟩
  · by_contra! h
    obtain ⟨⟨h2, h3⟩, _, h4⟩ := h
    have h5 := le_ht (cup := cup) (x := pt t) (H.on_mem h2.1) h3
    rw [H.ht_h (h2.2.1.occ h1.2) (by omega)] at h4
    omega
  · split_ifs with h0
    swap
    · exact allC_nil.2 trivial
    simp only [allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, H.tru_lt, H.tru_rk', or_false, and_true]
    by_contra! h
    obtain ⟨h2, h3, h4⟩ := h
    have h3 := h3 h2
    have h4 := h4 h2
    have m1 := H.on_mem h2.1
    have m2 := H.on_mem h2.2.1
    rw [H.ht_h (h2.1.occ h1.1) (by omega)] at h0 h4
    obtain ⟨w, hw, h5, h6⟩ := ht_spec (a := a + 1) h0
    have h7 := (R_mem (show 1 ≤ R cup T false w (pt s) by omega)).2.2
    by_cases hc : cup w (pt s) (pt t)
    · have := H.pic.R_step (u := true) hw m1 m2 h7 h2.2.2 (by simpa [col] using hc)
      omega
    · have := H.pic.R_step (u := false) hw m1 m2 h7 h2.2.2 (by simpa [col] using hc)
      omega

theorem corner_ok (ht : t ∈ states) : AllC (val cup T X pt) (cornerC t) := by
  unfold cornerC
  simp only [allC_flatMap]
  intro a _
  split_ifs with h0
  · exact allC_nil.2 trivial
  rw [not_or] at h0
  have h1 : 1 ≤ t.h (a + 1) := Nat.one_le_iff_ne_zero.2 h0.1
  simp only [allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, tru_occ, tru_neg, val, H.tru_rk', H.tru_rk h1, or_false, and_true]
  refine ⟨?_, fun s _ => ⟨not_or_of_imp fun h => ⟨h.1, h.2.1⟩, not_or_of_imp fun h => ⟨h.1, h.2.2⟩⟩⟩
  refine or_iff_not_imp_left.2 fun h => ?_
  have h := not_not.1 h
  have ho := h.occ (states_tail ht)
  rw [H.ht_h ho (by omega)] at h1
  obtain ⟨w, hw, h5, h6⟩ := ht_spec h1
  have hwt := (R_mem (show 1 ≤ R cup T false w (pt t) by omega)).2.2
  have hw := H.down (H.of_occ ho).1 hw hwt.le
  have h7 : Lt cup X pt (Own.lab box cup X w) t := ⟨.inr ⟨w, hw, rfl⟩, h, by rwa [H.pts w hw]⟩
  have h8 : a + 1 ≤ R cup T false (pt (Own.lab box cup X w)) (pt t) := by rwa [H.pts w hw]
  have h9 : t.h (a + 1) ≤ R cup T true (pt (Own.lab box cup X w)) (pt t) := by
    rw [H.pts w hw, h6, H.ht_h ho (by omega)]
  refine ⟨_, List.mem_map.2 ⟨Own.lab box cup X w, List.mem_filter.2 ⟨H.mem w hw, ?_⟩, rfl⟩, ⟨h7, h8, h9⟩⟩
  rw [Bool.and_eq_true, not_isFalse (H.tru_rk'.2 ⟨h7, h8⟩), not_isFalse ((H.tru_rk (Nat.one_le_iff_ne_zero.2 h0.1)).2 ⟨h7, h9⟩)]
  exact ⟨rfl, rfl⟩

theorem grow_ok : AllC (val cup T X pt) (growC x y z) := by
  unfold growC
  simp only [allC_flatMap, allC_map, goodC_cons, goodC_nil, tru_not, tru_col, tru_sg, H.tru_lt, H.tru_rk', or_false]
  intro u _ k _
  by_contra! h
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  have h6 := H.pic.R_step (H.on_mem h2.1) (H.on_mem h2.2.1) (H.on_mem h4.2.1) h2.2.2 h4.2.2 ((sgn_col h2.2.2 h4.2.2).1 h1)
  have := h5 h4
  omega

theorem slope_ok : AllC (val cup T X pt) (slopeC x y z) := by
  classical
  unfold slopeC
  simp only [allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, tru_col, tru_sg, H.tru_lt, H.tru_rk', or_false, and_true]
  intro u _ k _
  constructor
  · by_contra! h
    obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
    have h6 := rk_mono (H.pic.rule.col u) (Q := T) (H.on_mem h2.1) (H.on_mem h4.2.1) h2.2.2 h4.2.2 ((sgn_col h2.2.2 h4.2.2).1 h1)
    have h7 := h5 ⟨h2.1, h4.2.1, h2.2.2.trans h4.2.2⟩
    unfold R at h3 h7
    exact absurd (h3.trans (by convert h6)) (not_le.2 h7)
  · by_contra h
    simp only [not_or, not_not] at h
    obtain ⟨h1, ⟨h2, h3⟩, h4, h4', h5⟩ := h
    have h6 := rk_mono' (H.pic.rule.col u) (Q := T) (H.on_mem h4.1) (H.on_mem h4.2.1) h4.2.2 h4'.2.2 (fun hc => h1 ((sgn_col h4.2.2 h4'.2.2).2 hc))
    have h7 := not_le.1 fun h => h5 ⟨h4, h⟩
    unfold R at h3 h7
    exact absurd (h3.trans (by convert h6)) (not_le.2 h7)

theorem chain_ok : AllC (val cup T X pt) (chainC x y z) := by
  classical
  unfold chainC
  simp only [allC_append, allC_flatMap, allC_map, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_pos, tru_neg, val, or_false, and_true]
  refine ⟨fun u _ m hm => ?_, fun p hp => ⟨?_, ?_⟩⟩
  · refine not_or_of_imp fun h => ?_
    have h1 : 4 ≤ m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      omega
    rw [H.tru_rk (by omega)]
    refine ⟨⟨h.1, h.2.1, h.2.2.lt'⟩, ?_⟩
    have h2 := h.2.2
    rw [← Nat.sub_add_cancel (show 1 ≤ m by omega)] at h2
    exact h2.rk
  · refine not_or_of_imp fun h => ?_
    obtain ⟨A, hA, hc, h'⟩ := h.2.2.toCc
    exact ⟨A, hA, fun a ha b hb c hd h1 h2 => by simpa [col] using hc a ha b hb c hd h1 h2, h'⟩
  · by_contra! h
    obtain ⟨⟨_, _, h1⟩, h2⟩ := h
    have h9 : p.1 + p.2 = 9 ∧ 3 ≤ p.1 := by
      simp only [gons, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp
    have h0 := (h1.lt (by omega)).trans h1.lt'
    obtain ⟨B, hB, hc, hn, b1, b2, b3⟩ := h1.toCc
    obtain ⟨A, hA, hc', hn', a1, a2, a3⟩ := h2
    have := H.pic.seven A hA B hB hc' (isCap_col.1 hc) _ _ h0 a1 a2 b1 b2 a3 b3
    omega

theorem path_ok : AllC (val cup T X pt) (pathC x y z w) := by
  unfold pathC
  simp only [allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, tru_col, tru_sg, H.tru_lt, tru_pos, tru_neg, val, or_false, and_true]
  intro u _
  constructor
  · by_contra! h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine h6 h2.2.1 h3.2.1 ?_
    exact Ch.four (H.pic.rule.col u) (H.on_mem h1.1) (H.on_mem h1.2.1) (H.on_mem h2.2.1) (H.on_mem h3.2.1) h1.2.2 h2.2.2 h3.2.2
      ((sgn_col h1.2.2 h2.2.2).1 h4) ((sgn_col h2.2.2 h3.2.2).1 h5)
  · by_contra! h
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
    exact h6 h2 h4.2.1 (h3.extend (H.pic.rule.col u) (H.on_mem h4.2.1) h4.2.2 ((sgn_col h3.lt' h4.2.2).1 h5))

theorem four_ok : AllC (val cup T X pt) (fourC x y z w) := by
  unfold fourC
  simp only [allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, tru_col, tru_sg, H.tru_lt, or_false, and_true]
  intro u _
  by_cases h1 : Lt cup X pt x y
  swap
  · simp only [h1, not_false_iff, true_or, and_self]
  by_cases h2 : Lt cup X pt y z
  swap
  · simp only [h2, not_false_iff, true_or, or_true, and_self]
  by_cases h3 : Lt cup X pt z w
  swap
  · simp only [h3, not_false_iff, true_or, or_true, and_self]
  have hr := H.pic.rule _ _ _ _ h1.2.2 h2.2.2 h3.2.2
  simp only [sg_iff h1.2.2 h2.2.2, sg_iff h1.2.2 (h2.2.2.trans h3.2.2), sg_iff (h1.2.2.trans h2.2.2) h3.2.2, sg_iff h2.2.2 h3.2.2, h1, h2, h3, not_true,
    false_or]
  clear h1 h2 h3 H
  revert hr
  generalize cup (pt x) (pt y) (pt z) = A
  generalize cup (pt x) (pt y) (pt w) = B
  generalize cup (pt x) (pt z) (pt w) = D
  generalize cup (pt y) (pt z) (pt w) = E
  by_cases hA : A <;> by_cases hB : B <;> by_cases hD : D <;> by_cases hE : E <;> cases u <;> simp [hA, hB, hD, hE]

theorem turn_ok : AllC (val cup T X pt) (turnC x y) := by
  unfold turnC
  split_ifs
  · simp only [allC_flatMap, allC_append]
    exact fun z _ => ⟨⟨⟨H.grow_ok, H.slope_ok⟩, H.chain_ok⟩, fun w _ => ⟨H.path_ok, H.four_ok⟩⟩
  · exact allC_nil.2 trivial

/-! ### The last point of `X` -/

/-- A point of `X` that is not the last one has a later point. -/
theorem later {y : P} (hy : y ∈ X) (hl : ∀ x ∈ X, x ≤ y) (hs : Occ box cup X s) (h : s ≠ Own.lab box cup X y) : GoodC (val cup T X pt) (laterL s) := by
  obtain ⟨m1, l1⟩ := H.of_occ hs
  have h1 : Lt cup X pt s (Own.lab box cup X y) := ⟨.inr hs, .inr ⟨y, hy, rfl⟩, by
    rw [H.pts y hy]
    exact lt_of_le_of_ne (hl _ m1) fun e => h (by rw [← l1, e])⟩
  exact ⟨_, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨H.mem y hy, H.may_of_lt h1⟩, rfl⟩, H.tru_lt.2 h1⟩

theorem tail_ok : AllC (val cup T X pt) tailC := by
  unfold tailC
  simp only [allC_append, allC_cons, allC_nil, allC_map, goodC_cons, goodC_nil, tru_not, tru_occ, tru_sg, or_false, and_true]
  refine ⟨⟨(sg_iff H.lt01 H.lt12).2 H.cup1, (sg_iff H.lt12 H.lt23).2 H.cup2⟩, fun s hs => not_or_of_imp fun h => ?_⟩
  obtain ⟨y, hy, hl, hc⟩ := H.cup0
  by_cases h1 : s = Own.lab box cup X y
  · left
    rw [h1, H.pts y hy]
    exact (sg_iff (H.after y hy) H.lt01).2 hc
  · exact .inr (H.later hy hl (h.occ (states_tail hs)) h1)

/-- What `Par.last` says about the label of the last point. -/
def _root_.Heptagon.Term.Last.Says (l : Last) (s : St) : Prop :=
  match l with
  | .any => True
  | .low => (noCupEnd s && noCapEnd s) = true
  | .through => (noCupEnd s && noCapEnd s) = false

theorem last_ok {p : Par} {y : P} (hy : y ∈ X) (hl : ∀ x ∈ X, x ≤ y) (h : p.last.Says (Own.lab box cup X y)) : AllC (val cup T X pt) (lastC p) := by
  have key : ∀ f : St → Bool, f (Own.lab box cup X y) = false →
      AllC (val cup T X pt) ((states.filter f).map fun s => (occL s).not :: laterL s) := fun f hf => by
    simp only [allC_map, goodC_cons, tru_not, tru_occ]
    refine fun s hs => not_or_of_imp fun h1 => ?_
    obtain ⟨hs, h2⟩ := List.mem_filter.1 hs
    refine H.later hy hl (h1.occ (states_tail hs)) fun e => ?_
    rw [e, hf] at h2
    exact Bool.false_ne_true h2
  unfold lastC
  cases hp : p.last <;> rw [hp] at h
  · exact allC_nil.2 trivial
  · exact key _ (by have h' : (noCupEnd _ && noCapEnd _) = true := h; rw [h']; rfl)
  · exact key _ h

end Sit

/-! ### The counters -/

/-- What the counters need. -/
structure Nums (cup : P → P → P → Prop) (X : Finset P) (p : Par) : Prop where
  weight : num box cup X false twice ≤ 70 - p.w
  noCap : num box cup X true (states.filter noCapEnd) ≤ p.rc
  noCup : num box cup X true (states.filter noCupEnd) ≤ p.ra
  hi : num box cup X true lows ≤ p.hi
  lo : num box cup X false lows ≤ 20 - p.lo
  size : num box cup X false states ≤ 30

theorem tru_cnt {b : Bool} {L : List St} {r i j : ℕ} (hL : list r = (b, L)) :
    Tru (val cup T X pt) (Cf.cntL r i j) ↔ j ≤ num box cup X b (L.take i) := by
  unfold Cf.cntL
  split_ifs with h0 h1
  · exact iff_of_true trivial (by omega)
  · have := num_take_le (C := box) (cup := cup) (K := X) (b := b) (L := L) (i := i)
    exact iff_of_false id (by omega)
  · simp only [tru_pos, val, hL]

theorem count_ok {b : Bool} {L : List St} {r m : ℕ} (hL : list r = (b, L)) (ht : ∀ s ∈ L, isTail s = false) (h : num box cup X b L ≤ m) :
    AllC (val cup T X pt) (Cf.countC r b L m) := by
  unfold Cf.countC
  simp only [allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, tru_col, tru_pos, tru_cnt hL, or_false, and_true]
  intro i hi
  have hi := List.mem_range.1 hi
  have h1 := num_succ (C := box) (cup := cup) (K := X) (b := b) hi
  have h2 := (num_mono (C := box) (cup := cup) (K := X) (b := b) (L := L) (i := i + 1)).trans h
  have h4 : On cup X (L.getD i []) ↔ Occ box cup X (L.getD i []) := by
    refine ⟨fun h => h.occ (ht _ ?_), .inr⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  simp only [val, h4]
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

theorem twice_mem (h : s ∈ twice) : s ∈ states := by
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
  have : s = a := by
    rcases List.mem_append.1 h with h | h <;> split_ifs at h <;> simp_all
  rwa [this]

theorem size_ok {p : Par} (N : Nums cup X p) : AllC (val cup T X pt) (sizeC p) := by
  have h1 : ∀ s ∈ states, isTail s = false := fun s => states_tail
  have h2 : ∀ (f : St → Bool), ∀ s ∈ states.filter f, isTail s = false := fun f s hs => states_tail (List.mem_filter.1 hs).1
  unfold sizeC
  simp only [allC_append]
  exact ⟨⟨⟨⟨⟨count_ok (r := 0) rfl (fun s hs => h1 s (twice_mem hs)) N.weight, count_ok (r := 1) rfl (h2 noCapEnd) N.noCap⟩, count_ok (r := 2) rfl (h2 noCupEnd) N.noCup⟩,
    count_ok (r := 3) rfl (h2 fun s => noCupEnd s && noCapEnd s) N.hi⟩, count_ok (r := 4) rfl (h2 fun s => noCupEnd s && noCapEnd s) N.lo⟩, count_ok (r := 5) rfl h1 N.size⟩

/-- **Every clause holds.** -/
theorem base_ok {p : Par} (H : Sit cup T X pt) (h2 : 2 ≤ #X) {y : P} (hy : y ∈ X) (hl : ∀ x ∈ X, x ≤ y) (hp : p.last.Says (Own.lab box cup X y)) (N : Nums cup X p) :
    AllC (val cup T X pt) (base p) := by
  unfold base
  simp only [allC_append, allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, or_false, and_true, tru_occ]
  exact ⟨⟨⟨⟨⟨⟨.inr (occ_zero (card_pos.1 (by omega))), .inr (occ_one h2 (by decide))⟩, fun t ht => H.corner_ok ht⟩,
    fun s _ t _ => ⟨⟨⟨H.order_ok, H.rank_ok⟩, H.label_ok⟩, H.turn_ok⟩⟩, H.tail_ok⟩, H.last_ok hy hl hp⟩, size_ok N⟩

end Heptagon.Term

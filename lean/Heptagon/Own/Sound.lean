module

public import Heptagon.Own.Label

/-!
# Every clause of `Cf.base` holds in a set of the class

`pt` gives the point with a label. `val`: the meaning of the variables. `base_ok`: all clauses hold; `Rows`: what the counters need.
-/

@[expose] public section

open Finset

namespace Heptagon.Own

open FourCap Cover22 Heptagon.Cnf

/-! ### Clauses under an assignment of propositions -/

section Logic

/-- Truth of a literal. -/
def Tru (v : Va → Prop) : Li → Prop
  | .tt => True
  | .ff => False
  | .pos x => v x
  | .neg x => ¬ v x

/-- Some literal of the clause is true. -/
def GoodC (v : Va → Prop) (c : Cl) : Prop := ∃ l ∈ c, Tru v l

/-- Every clause has a true literal. -/
def AllC (v : Va → Prop) (F : List Cl) : Prop := ∀ c ∈ F, GoodC v c

variable {v : Va → Prop} {α : Type*}

theorem not_unsatC {F : List Cl} (h : AllC v F) : ¬ Unsat F := by
  classical
  refine fun hU => hU ⟨fun x => decide (v x), fun c hc => ?_⟩
  obtain ⟨l, hl, ht⟩ := h c hc
  refine ⟨l, hl, ?_⟩
  cases l with
  | tt => rfl
  | ff => exact ht.elim
  | pos x => exact decide_eq_true ht
  | neg x =>
    have h1 : ¬ v x := ht
    simp [Lit.eval, h1]

theorem tru_not {l : Li} : Tru v l.not ↔ ¬ Tru v l := by
  cases l <;> simp [Lit.not, Tru]

theorem tru_pos {x : Va} : Tru v (.pos x) ↔ v x := Iff.rfl

theorem tru_neg {x : Va} : Tru v (.neg x) ↔ ¬ v x := Iff.rfl

theorem tru_col {u : Bool} {l : Li} : Tru v (colL u l) ↔ (Tru v l ↔ u = true) := by
  cases u <;> simp [colL, tru_not]

theorem goodC_nil : GoodC v [] ↔ False := by simp [GoodC]

theorem goodC_cons {l : Li} {c : Cl} : GoodC v (l :: c) ↔ Tru v l ∨ GoodC v c := by simp [GoodC]

theorem allC_nil : AllC v [] ↔ True := by simp [AllC]

theorem allC_cons {c : Cl} {F : List Cl} : AllC v (c :: F) ↔ GoodC v c ∧ AllC v F := by simp [AllC]

theorem allC_append {F G : List Cl} : AllC v (F ++ G) ↔ AllC v F ∧ AllC v G := by
  simp only [AllC, List.mem_append, or_imp, forall_and]

theorem allC_flatMap {l : List α} {f : α → List Cl} : AllC v (l.flatMap f) ↔ ∀ a ∈ l, AllC v (f a) := by
  simp only [AllC, List.mem_flatMap, forall_exists_index, and_imp]
  exact ⟨fun h a ha c hc => h c a ha hc, fun h c a ha hc => h a ha c hc⟩

theorem allC_map {l : List α} {f : α → Cl} : AllC v (l.map f) ↔ ∀ a ∈ l, GoodC v (f a) := by
  simp only [AllC, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

theorem not_isFalse {l : Li} (h : Tru v l) : isFalse l = false := by cases l <;> simp_all [isFalse, Tru]

end Logic

/-! ### The meaning of the variables -/

variable {P : Type} [LinearOrder P]

section Defs

variable (C : Cf) (cup : P → P → P → Prop) (K : Finset P) (pt : St → P)

/-- Some point has the label `s`. -/
def Occ (s : St) : Prop := ∃ x ∈ K, lab C cup K x = s

/-- The point with label `s` is before the point with label `t`. -/
def Lt (s t : St) : Prop := Occ C cup K s ∧ Occ C cup K t ∧ pt s < pt t

/-- The five counted lists, with the value that is counted. -/
def _root_.Heptagon.Own.Cf.list (r : ℕ) : Bool × List St :=
  match r with
  | 0 => (false, C.states)
  | 1 => (true, C.rowA)
  | 2 => (true, C.rowB)
  | 3 => (true, C.rowC)
  | 4 => (true, C.rowE)
  | _ => (true, C.states)

open scoped Classical in
/-- How many labels of `L` are taken (`b = true`) or free. -/
noncomputable def num (b : Bool) (L : List St) : ℕ := L.countP fun s => decide (Occ C cup K s ↔ b = true)

/-- The meaning of the variables. -/
def val : Va → Prop
  | .occ s => Occ C cup K s
  | .lt s t => Lt C cup K pt s t
  | .inc u s t k => Lt C cup K pt s t ∧ k ≤ R cup K u (pt s) (pt t)
  | .cor s t a => Lt C cup K pt s t ∧ a ≤ R cup K false (pt s) (pt t) ∧ t.h a ≤ R cup K true (pt s) (pt t)
  | .sg x y z => sgn cup (pt x) (pt y) (pt z)
  | .ch u m x y z => Occ C cup K y ∧ Occ C cup K z ∧ Ch (col cup u) K m (pt x) (pt y) (pt z)
  | .cupTo m s t => Cc cup K m (pt s) (pt t)
  | .cnt r i j => j ≤ num C cup K (C.list r).1 ((C.list r).2.take i)

/-- What the counters need. -/
structure Rows : Prop where
  size : num C cup K false C.states ≤ C.states.length - C.n
  row : ∀ R, C.row = some R → num C cup K true C.rowA ≤ R ∧ num C cup K true C.rowB ≤ R ∧ num C cup K true C.rowC ≤ R ∧ num C cup K true C.rowE ≤ R ∧
    num C cup K true C.states ≤ C.n
  two : 2 ≤ #K

end Defs

variable {C : Cf} {cup : P → P → P → Prop} {K : Finset P} {pt : St → P} {s t x y z w : St} {u : Bool} {k a : ℕ}

theorem sgn_col {a b c : P} (h1 : a < b) (h2 : b < c) : (sgn cup a b c ↔ u = true) ↔ col cup u a b c := by
  rw [sg_iff h1 h2, col]

theorem tru_sg {i j k : St} : Tru (val C cup K pt) (sgL i j k) ↔ sgn cup (pt i) (pt j) (pt k) := by
  have s1 := fun a b c : P => sg_swap (cup := cup) a b c
  have s2 := fun a b c : P => sg_swap' (cup := cup) a b c
  unfold sgL
  split_ifs <;> simp only [tru_pos, val]
  · rw [s2]
  · rw [s1, s2]
  · rw [s1]
  · rw [s2, s1]
  · rw [s1, s2, s1]

namespace Pic

variable (G : Pic C cup K) (hpt : ∀ x ∈ K, pt (lab C cup K x) = x)

include hpt in
theorem of_occ (h : Occ C cup K s) : pt s ∈ K ∧ lab C cup K (pt s) = s := by
  obtain ⟨x, hx, rfl⟩ := h
  rw [hpt x hx]
  exact ⟨hx, rfl⟩

include G hpt

theorem fe_of_lt (h : Lt C cup K pt s t) : C.fe s t = true := by
  obtain ⟨h1, h1'⟩ := of_occ hpt h.1
  obtain ⟨h2, h2'⟩ := of_occ hpt h.2.1
  have := G.fe h1 h2 h.2.2
  rwa [h1', h2'] at this

theorem tru_lt : Tru (val C cup K pt) (C.ltL s t) ↔ Lt C cup K pt s t := by
  unfold Cf.ltL
  split_ifs with h
  · exact Iff.rfl
  · exact iff_of_false id fun h1 => h (G.fe_of_lt hpt h1)

theorem tru_rk (_ : 1 ≤ k) : Tru (val C cup K pt) (C.rkL u s t k) ↔ Lt C cup K pt s t ∧ k ≤ R cup K u (pt s) (pt t) := by
  unfold Cf.rkL
  split_ifs with h h'
  · refine ⟨fun h1 => ⟨h1, ?_⟩, fun h1 => h1.1⟩
    have h2 : Lt C cup K pt s t := h1
    obtain ⟨h3, h3'⟩ := of_occ hpt h2.1
    obtain ⟨h4, h4'⟩ := of_occ hpt h2.2.1
    have := G.mn_le (u := u) h3 h4 h2.2.2
    rw [h3', h4'] at this
    exact (Nat.le_of_ble_eq_true h').trans this
  · exact Iff.rfl
  · refine iff_of_false id fun h1 => h ?_
    obtain ⟨h3, h3'⟩ := of_occ hpt h1.1.1
    obtain ⟨h4, h4'⟩ := of_occ hpt h1.1.2.1
    have := G.le_mx (u := u) h3 h4 h1.1.2.2
    rw [h3', h4'] at this
    rw [Bool.and_eq_true]
    exact ⟨G.fe_of_lt hpt h1.1, Nat.ble_eq_true_of_le (h1.2.trans this)⟩

theorem tru_rk' : Tru (val C cup K pt) (C.rkL u s t (k + 1)) ↔ Lt C cup K pt s t ∧ k + 1 ≤ R cup K u (pt s) (pt t) :=
  G.tru_rk hpt (by omega)

theorem ht_h (h : Occ C cup K s) (ha : 1 ≤ a) : s.h a = ht cup K a (pt s) := by
  obtain ⟨_, h'⟩ := of_occ hpt h
  conv_lhs => rw [← h']
  exact G.h_lab ha

/-! ### The clause groups -/

theorem order_ok : AllC (val C cup K pt) (C.orderC s t) := by
  unfold Cf.orderC
  by_cases hst : s = t
  · rw [ite_eq_left hst]
    exact allC_nil.2 trivial
  rw [ite_eq_right hst]
  refine allC_append.2 ⟨?_, ?_⟩
  · simp only [allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, G.tru_lt hpt, tru_pos, tru_neg, val, or_false, and_true]
    refine ⟨not_or_of_imp fun h => h.1, not_or_of_imp fun h => h.2.1, ?_, ?_⟩
    · by_contra! h
      exact lt_asymm h.1.2.2 h.2.2.2
    · by_contra! h
      obtain ⟨o1, o2, h3, h4⟩ := h
      obtain ⟨m1, l1⟩ := of_occ hpt o1
      obtain ⟨m2, l2⟩ := of_occ hpt o2
      rcases lt_trichotomy (pt s) (pt t) with h5 | h5 | h5
      · exact h3 ⟨o1, o2, h5⟩
      · exact hst (by rw [← l1, ← l2, h5])
      · exact h4 ⟨o2, o1, h5⟩
  · split_ifs
    swap
    · exact allC_nil.2 trivial
    simp only [allC_map, goodC_cons, goodC_nil, tru_not, G.tru_lt hpt, or_false]
    intro r _
    by_contra! h
    exact h.2.2 ⟨h.1.1, h.2.1.2.1, h.1.2.2.trans h.2.1.2.2⟩

theorem label_ok : AllC (val C cup K pt) (C.labelC s t) := by
  unfold Cf.labelC
  split_ifs with h1
  swap
  · exact allC_nil.2 trivial
  simp only [allC_append, allC_flatMap, allC_map, allC_cons, goodC_cons, goodC_nil, tru_not, G.tru_rk' hpt, or_false]
  refine ⟨fun u _ k _ => ?_, fun a _ => ⟨?_, ?_⟩⟩
  · by_contra! h
    have := h.2 h.1.1
    omega
  · by_contra! h
    obtain ⟨⟨h2, h3⟩, _, h4⟩ := h
    have h5 := le_ht (cup := cup) (x := pt t) (of_occ hpt h2.1).1 h3
    rw [G.ht_h hpt h2.2.1 (by omega)] at h4
    omega
  · split_ifs with h0
    swap
    · exact allC_nil.2 trivial
    simp only [allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, G.tru_lt hpt, G.tru_rk' hpt, or_false, and_true]
    by_contra! h
    obtain ⟨h2, h3, h4⟩ := h
    have h3 := h3 h2
    have h4 := h4 h2
    have m1 := (of_occ hpt h2.1).1
    have m2 := (of_occ hpt h2.2.1).1
    rw [G.ht_h hpt h2.1 (by omega)] at h0 h4
    obtain ⟨w, hw, h5, h6⟩ := ht_spec (a := a + 1) h0
    have h7 := (R_mem (show 1 ≤ R cup K false w (pt s) by omega)).2.2
    by_cases hc : cup w (pt s) (pt t)
    · have := G.R_step (u := true) hw m1 m2 h7 h2.2.2 (by simpa [col] using hc)
      omega
    · have := G.R_step (u := false) hw m1 m2 h7 h2.2.2 (by simpa [col] using hc)
      omega

theorem corner_ok : AllC (val C cup K pt) (C.cornerC t) := by
  unfold Cf.cornerC
  simp only [allC_flatMap]
  intro a _
  split_ifs with h0
  · exact allC_nil.2 trivial
  rw [not_or] at h0
  have h1 : 1 ≤ t.h (a + 1) := Nat.one_le_iff_ne_zero.2 h0.1
  simp only [allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_neg, val, G.tru_rk' hpt, G.tru_rk hpt h1, or_false, and_true]
  refine ⟨?_, fun s _ => ⟨not_or_of_imp fun h => ⟨h.1, h.2.1⟩, not_or_of_imp fun h => ⟨h.1, h.2.2⟩⟩⟩
  refine or_iff_not_imp_left.2 fun h => ?_
  have h := not_not.1 h
  obtain ⟨m1, l1⟩ := of_occ hpt h
  rw [G.ht_h hpt h (by omega)] at h1
  obtain ⟨w, hw, h5, h6⟩ := ht_spec h1
  have h7 : Lt C cup K pt (lab C cup K w) t := ⟨⟨w, hw, rfl⟩, h, by
    rw [hpt w hw]
    exact (R_mem (show 1 ≤ R cup K false w (pt t) by omega)).2.2⟩
  have h8 : a + 1 ≤ R cup K false (pt (lab C cup K w)) (pt t) := by rwa [hpt w hw]
  have h9 : t.h (a + 1) ≤ R cup K true (pt (lab C cup K w)) (pt t) := by
    rw [hpt w hw, h6, G.ht_h hpt h (by omega)]
  refine ⟨_, List.mem_map.2 ⟨lab C cup K w, List.mem_filter.2 ⟨G.lab_mem w, ?_⟩, rfl⟩, ⟨h7, h8, h9⟩⟩
  rw [Bool.and_eq_true, not_isFalse ((G.tru_rk' hpt).2 ⟨h7, h8⟩),
    not_isFalse ((G.tru_rk hpt (Nat.one_le_iff_ne_zero.2 h0.1)).2 ⟨h7, h9⟩)]
  exact ⟨rfl, rfl⟩

theorem grow_ok : AllC (val C cup K pt) (C.growC x y z) := by
  unfold Cf.growC
  simp only [allC_flatMap, allC_map, goodC_cons, goodC_nil, tru_not, tru_col, tru_sg, G.tru_lt hpt, G.tru_rk' hpt, or_false]
  intro u _ k _
  by_contra! h
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  have h6 := G.R_step (of_occ hpt h2.1).1 (of_occ hpt h2.2.1).1 (of_occ hpt h4.2.1).1 h2.2.2 h4.2.2 ((sgn_col h2.2.2 h4.2.2).1 h1)
  have := h5 h4
  omega

theorem slope_ok : AllC (val C cup K pt) (C.slopeC x y z) := by
  classical
  unfold Cf.slopeC
  simp only [allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, tru_col, tru_sg, G.tru_lt hpt, G.tru_rk' hpt, or_false, and_true]
  intro u _ k _
  constructor
  · by_contra! h
    obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
    have h6 := rk_mono (G.rule.col u) (Q := K) (of_occ hpt h2.1).1 (of_occ hpt h4.2.1).1 h2.2.2 h4.2.2 ((sgn_col h2.2.2 h4.2.2).1 h1)
    have h7 := h5 ⟨h2.1, h4.2.1, h2.2.2.trans h4.2.2⟩
    unfold R at h3 h7
    exact absurd (h3.trans (by convert h6)) (not_le.2 h7)
  · by_contra h
    simp only [not_or, not_not] at h
    obtain ⟨h1, ⟨h2, h3⟩, h4, h4', h5⟩ := h
    have h6 := rk_mono' (G.rule.col u) (Q := K) (of_occ hpt h4.1).1 (of_occ hpt h4.2.1).1 h4.2.2 h4'.2.2
      (fun hc => h1 ((sgn_col h4.2.2 h4'.2.2).2 hc))
    have h7 := not_le.1 fun h => h5 ⟨h4, h⟩
    unfold R at h3 h7
    exact absurd (h3.trans (by convert h6)) (not_le.2 h7)

theorem chain_ok : AllC (val C cup K pt) (C.chainC x y z) := by
  classical
  unfold Cf.chainC
  simp only [allC_append, allC_flatMap, allC_map, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_pos, tru_neg, val, or_false, and_true]
  refine ⟨fun u _ m hm => ?_, fun p hp => ⟨?_, ?_⟩⟩
  · refine not_or_of_imp fun h => ?_
    have h1 : 4 ≤ m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      omega
    rw [G.tru_rk hpt (by omega)]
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
      have h3 := (List.mem_filter.1 hp).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl <;> simp
    have h0 := (h1.lt (by omega)).trans h1.lt'
    obtain ⟨B, hB, hc, hn, b1, b2, b3⟩ := h1.toCc
    obtain ⟨A, hA, hc', hn', a1, a2, a3⟩ := h2
    have := G.seven A hA B hB hc' (isCap_col.1 hc) _ _ h0 a1 a2 b1 b2 a3 b3
    omega

theorem path_ok : AllC (val C cup K pt) (C.pathC x y z w) := by
  unfold Cf.pathC
  simp only [allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, tru_col, tru_sg, G.tru_lt hpt, tru_pos, tru_neg, val, or_false, and_true]
  intro u _
  constructor
  · by_contra! h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine h6 h2.2.1 h3.2.1 ?_
    exact Ch.four (G.rule.col u) (of_occ hpt h1.1).1 (of_occ hpt h1.2.1).1 (of_occ hpt h2.2.1).1 (of_occ hpt h3.2.1).1 h1.2.2 h2.2.2 h3.2.2
      ((sgn_col h1.2.2 h2.2.2).1 h4) ((sgn_col h2.2.2 h3.2.2).1 h5)
  · by_contra! h
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
    exact h6 h2 h4.2.1 (h3.extend (G.rule.col u) (of_occ hpt h4.2.1).1 h4.2.2 ((sgn_col h3.lt' h4.2.2).1 h5))

theorem four_ok : AllC (val C cup K pt) (C.fourC x y z w) := by
  unfold Cf.fourC
  simp only [allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, tru_col, tru_sg, G.tru_lt hpt, or_false, and_true]
  intro u _
  by_cases h1 : Lt C cup K pt x y
  swap
  · simp only [h1, not_false_iff, true_or, and_self]
  by_cases h2 : Lt C cup K pt y z
  swap
  · simp only [h2, not_false_iff, true_or, or_true, and_self]
  by_cases h3 : Lt C cup K pt z w
  swap
  · simp only [h3, not_false_iff, true_or, or_true, and_self]
  have hr := G.rule _ _ _ _ h1.2.2 h2.2.2 h3.2.2
  simp only [sg_iff h1.2.2 h2.2.2, sg_iff h1.2.2 (h2.2.2.trans h3.2.2), sg_iff (h1.2.2.trans h2.2.2) h3.2.2, sg_iff h2.2.2 h3.2.2, h1, h2, h3, not_true,
    false_or]
  clear h1 h2 h3 G hpt
  revert hr
  generalize cup (pt x) (pt y) (pt z) = A
  generalize cup (pt x) (pt y) (pt w) = B
  generalize cup (pt x) (pt z) (pt w) = D
  generalize cup (pt y) (pt z) (pt w) = E
  by_cases hA : A <;> by_cases hB : B <;> by_cases hD : D <;> by_cases hE : E <;> cases u <;> simp [hA, hB, hD, hE]

theorem turn_ok : AllC (val C cup K pt) (C.turnC x y) := by
  unfold Cf.turnC
  split_ifs
  · simp only [allC_flatMap, allC_append]
    exact fun z _ => ⟨⟨⟨G.grow_ok hpt, G.slope_ok hpt⟩, G.chain_ok hpt⟩, fun w _ => ⟨G.path_ok hpt, G.four_ok hpt⟩⟩
  · exact allC_nil.2 trivial

end Pic

end Heptagon.Own

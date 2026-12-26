module

public import Heptagon.UZ.Formula
public import Heptagon.Chain43.Chain

/-!
# Every clause of the formula for points without through points holds

`Two cup K U Z`: the set `K` consists of `U` (no chain with four edges ends there) and `Z` (none starts there). `nm x`: the name of a point. `val`: the meaning of the
variables. The facts about start labels are those about end labels in the opposite order.
-/

@[expose] public section

open Finset

namespace Heptagon.UZ

open FourCap Cover22 Heptagon.Cnf LastLow
open Heptagon.Own (St R ht R_mem one_le_R le_ht ht_spec ht_anti col_neg R_neg sgn_col)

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

/-! ### Labels of low points -/

/-- The label of `x` in `K`, for a point that ends no chain with four edges. -/
noncomputable def lbl {P : Type} [LinearOrder P] (cup : P → P → P → Prop) (K : Finset P) (x : P) : St := Own.lab box cup K x

section Low

variable {P : Type} [LinearOrder P] {cup : P → P → P → Prop} {K U X : Finset P} {x y z w : P} {u : Bool} {a b : ℕ}

theorem h_lab (G : Low 3 cup K X) (hx : x ∈ X) (h : 1 ≤ a) : (lbl cup K x).h a = ht cup K a x := by
  unfold St.h lbl Own.lab
  by_cases h1 : a ≤ 3
  · have h2 : a - 1 < box.ca := by change a - 1 < 3; omega
    simp [List.getD_eq_getElem?_getD, h2, Nat.sub_add_cancel h]
  · rw [G.ht_zero hx (not_le.1 h1)]
    have h2 : box.ca ≤ a - 1 := by change 3 ≤ a - 1; omega
    simp [List.getD_eq_getElem?_getD, h2]

theorem lab_inj (G : Low 3 cup K X) (hx : x ∈ X) (hy : y ∈ X) (h : lbl cup K x = lbl cup K y) : x = y := G.label_inj hx hy h

theorem lab_mem (G : Low 3 cup K X) (hx : x ∈ X) : lbl cup K x ∈ states := Own.mem_states (C := box) (G.label_mem hx)

theorem R_pred (h : 2 ≤ R cup K u y z) : ∃ x ∈ K, x < y ∧ col cup u x y z ∧ R cup K u y z ≤ R cup K u x y + 1 := by
  classical
  exact rk_pred h

theorem le_width (G : Low 3 cup K X) (hy : y ∈ X) : R cup K false x y ≤ (lbl cup K x).width + 1 := by
  have h1 : R cup K false x y ≤ 3 := G.R_le hy
  unfold St.width lbl Own.lab
  rw [List.countP_map]
  have h2 : (List.range (R cup K false x y - 1)).countP ((fun s : ℕ => decide (0 < s)) ∘ fun i => ht cup K (i + 1) x) = R cup K false x y - 1 := by
    rw [List.countP_eq_length.2, List.length_range]
    intro i hi
    rw [List.mem_range] at hi
    have := Own.Pic.R_pred_ht (cup := cup) (K := K) (x := x) (y := y) (a := i + 1) (by omega) (by omega)
    simp only [Function.comp, decide_eq_true_eq]
    omega
  have h3 := (List.range_sublist.2 (show R cup K false x y - 1 ≤ box.ca from (Nat.sub_le _ _).trans h1)).countP_le
    (p := (fun s : ℕ => decide (0 < s)) ∘ fun i => ht cup K (i + 1) x)
  omega

theorem le_first (hx : x ∈ K) : R cup K true x y ≤ ht cup K 1 x + 1 := by
  by_cases h2 : 2 ≤ R cup K true x y
  · obtain ⟨w, hw, hwx, _, h3⟩ := R_pred h2
    have := le_ht (cup := cup) hw (one_le_R (cup := cup) (u := false) hw hx hwx)
    omega
  · omega

/-- The edge between two low points. -/
theorem fe_low (G : Low 3 cup K X) (hx : x ∈ X) (hy : y ∈ X) (h : x < y) : box.fe (lbl cup K x) (lbl cup K y) = true := by
  have hx' := G.sub hx
  have hy' := G.sub hy
  have h1 : (R cup K false x y, R cup K true x y) ∈ box.cells (lbl cup K x) (lbl cup K y) := by
    have a1 := one_le_R (cup := cup) (u := false) hx' hy' h
    have b1 := one_le_R (cup := cup) (u := true) hx' hy' h
    have a2 : R cup K false x y ≤ 3 := G.R_le hy
    have b2 : R cup K true x y ≤ 3 := G.R_le hy
    have h1 := G.ht_lt hx' hy' h
    have h3 := le_width G (x := x) hy
    have h4 := le_first (cup := cup) (y := y) hx'
    unfold Own.Cf.cells
    rw [List.mem_flatMap]
    refine ⟨R cup K false x y - 1, List.mem_range.2 (by change _ < 3; omega), List.mem_map.2 ⟨R cup K true x y - 1, List.mem_filter.2
      ⟨List.mem_range.2 (by change _ < 3; omega), ?_⟩, ?_⟩⟩
    · rw [Nat.sub_add_cancel a1, h_lab G hx le_rfl, h_lab G hx a1, h_lab G hy a1]
      simp only [Nat.ble_eq, Nat.blt_eq, Bool.and_eq_true]
      omega
    · rw [Nat.sub_add_cancel a1, Nat.sub_add_cancel b1]
  unfold Own.Cf.fe
  cases h2 : box.cells (lbl cup K x) (lbl cup K y) with
  | nil => rw [h2] at h1; simp at h1
  | cons => rfl

/-- A low point that isn't the first point of `K` has a label that isn't empty. -/
theorem lab_ne_zero (G : Low 3 cup K X) (hx : x ∈ X) (hw : w ∈ K) (h : w < x) : (lbl cup K x == box.zero) = false := by
  rw [beq_eq_false_iff_ne]
  intro e
  have h1 := h_lab G hx (a := 1) le_rfl
  rw [e] at h1
  have h2 := one_le_R (cup := cup) (u := true) hw (G.sub hx) h
  have h3 := h2.trans (le_ht (cup := cup) hw (one_le_R (cup := cup) (u := false) hw (G.sub hx) h))
  rw [← h1] at h3
  exact absurd h3 (by decide)

/-- An edge that starts at `x` makes every cell of the label of `x` longer. -/
theorem out_edge (G : Balanced 3 cup K) (hy : y ∈ K) (h : x < y) (h0 : 0 < ht cup K a x) :
    a + 1 ≤ R cup K false x y ∨ ht cup K a x + 1 ≤ R cup K true x y := by
  by_contra! hc
  obtain ⟨w, hw, h5, h6⟩ := ht_spec h0
  by_cases h1 : 1 ≤ a
  swap
  · obtain ⟨h7, h8, h9⟩ := R_mem (show 1 ≤ R cup K true w x by omega)
    have := one_le_R (cup := cup) (u := false) h8 hy h
    omega
  by_cases hc' : cup w x y
  · have := G.step (u := true) (x := w) (by omega) hy h (by simpa [col] using hc')
    omega
  · have := G.step (u := false) (x := w) (by omega) hy h (by simpa [col] using hc')
    omega

/-- The labels with cups and caps exchanged. -/
theorem lab_neg (G' : Low 3 (FourCap.neg cup) K X) (hx : x ∈ X) : lbl (FourCap.neg cup) K x = (lbl cup K x).tr 3 := by
  unfold lbl Own.lab St.tr
  change (List.range 3).map _ = _
  refine List.map_congr_left fun b _ => ?_
  rw [List.countP_map]
  have h1 : ht (FourCap.neg cup) K (b + 1) x ≤ box.ca := G'.ht_le hx
  conv_lhs => rw [← Own.countP_range_lt h1]
  refine List.countP_congr fun a _ => ?_
  simp only [Function.comp, decide_eq_true_eq]
  rw [← Nat.succ_le_iff, ← Nat.succ_le_iff (n := ht cup K (a + 1) x)]
  exact (Own.le_ht_neg_iff (by omega) (by omega)).symm

end Low

/-! ### Ranks from both sides -/

variable {P : Type} [LinearOrder P]

/-- Edges of a longest chain of colour `u` that ends (`q = false`) or starts (`q = true`) with the edge `x, y`. -/
noncomputable def rkv (cup : P → P → P → Prop) (K : Finset P) (q u : Bool) (x y : P) : ℕ :=
  if q then R (P := Pᵒᵈ) (Heptagon.rev cup) K u y x else R cup K u x y

section Glue

variable {cup : P → P → P → Prop} {K : Finset P} {x y z : P} {u : Bool}

theorem col_rev {c : P → P → P → Prop} (u : Bool) (x y z : P) : col (P := Pᵒᵈ) (Heptagon.rev c) u z y x ↔ col c u x y z := by
  cases u <;> exact Iff.rfl

/-- A chain that ends with `x, y`, a turn and a chain that starts with `y, z` are one chain. -/
theorem glue (G : Balanced 3 cup K) (G' : Balanced (P := Pᵒᵈ) 3 (Heptagon.rev cup) K) (n : ℕ) : ∀ x y z : P, x ∈ K → y ∈ K → z ∈ K → x < y → y < z → col cup u x y z →
    R (P := Pᵒᵈ) (Heptagon.rev cup) K u z y ≤ n → R cup K u x y + R (P := Pᵒᵈ) (Heptagon.rev cup) K u z y ≤ 4 := by
  induction n with
  | zero =>
    intro x y z hx hy hz h1 h2 _ h
    have := one_le_R (P := Pᵒᵈ) (cup := Heptagon.rev cup) (u := u) (x := z) (y := y) hz hy h2
    omega
  | succ n ih =>
    intro x y z hx hy hz h1 h2 hc h
    have h3 := G.step (one_le_R hx hy h1) hz h2 hc
    have h4 : R cup K u y z ≤ 4 := G.R_le
    by_cases h5 : 2 ≤ R (P := Pᵒᵈ) (Heptagon.rev cup) K u z y
    · obtain ⟨w, hw, hwz, hc', h6⟩ := R_pred (P := Pᵒᵈ) h5
      have h7 := G'.step (one_le_R (P := Pᵒᵈ) hw hz hwz) hy h2 hc'
      have := ih y z w hy hz hw h2 hwz ((col_rev u _ _ _).1 hc') (by omega)
      omega
    · omega

end Glue

/-! ### The two kinds of points -/

/-- `K` consists of `U`, where no chain with four edges ends, and `Z`, where none starts. -/
structure Two (cup : P → P → P → Prop) (K U Z : Finset P) : Prop where
  low : Low 3 cup K U
  high : Low (P := Pᵒᵈ) 3 (Heptagon.rev cup) K Z
  cover : ∀ x ∈ K, x ∉ U → x ∈ Z
  dis : ∀ x ∈ Z, x ∉ U
  seven : NoSeven cup K

section Defs

variable (cup : P → P → P → Prop) (K U : Finset P) (pt : Nm → P)

open scoped Classical in
/-- The name of a point. -/
noncomputable def nm (x : P) : Nm := if x ∈ U then (false, lbl cup K x) else (true, lbl (P := Pᵒᵈ) (Heptagon.rev cup) K x)

/-- Some point has the name `i`. -/
def Occ (i : Nm) : Prop := ∃ x ∈ K, nm cup K U x = i

/-- The point with name `i` is before the point with name `j`. -/
def Lt (i j : Nm) : Prop := Occ cup K U i ∧ Occ cup K U j ∧ pt i < pt j

open scoped Classical in
/-- How many names of `L` occur (`b = true`) or don't. -/
noncomputable def num (b : Bool) (L : List Nm) : ℕ := L.countP fun i => decide (Occ cup K U i ↔ b = true)

/-- The meaning of the variables. -/
def val : Va → Prop
  | .occ i => Occ cup K U i
  | .lt i j => Lt cup K U pt i j
  | .rk q u i j k => Lt cup K U pt i j ∧ k ≤ rkv cup K q u (pt i) (pt j)
  | .cor (false, s) o a => Lt cup K U pt o (false, s) ∧ a ≤ rkv cup K false false (pt o) (pt (false, s)) ∧ s.h a ≤ rkv cup K false true (pt o) (pt (false, s))
  | .cor (true, s) o a => Lt cup K U pt (true, s) o ∧ a ≤ rkv cup K true false (pt (true, s)) (pt o) ∧ s.h a ≤ rkv cup K true true (pt (true, s)) (pt o)
  | .sg x y z => sgn cup (pt x) (pt y) (pt z)
  | .ch u x y z => Occ cup K U y ∧ Occ cup K U z ∧ Ch (col cup u) K 4 (pt x) (pt y) (pt z)
  | .cupTo m s t => Cc cup K m (pt s) (pt t)
  | .cnt r i j => j ≤ num cup K U (list r).1 ((list r).2.take i)

end Defs

variable {cup : P → P → P → Prop} {K U Z : Finset P} {pt : Nm → P} {i j l o x y z w : Nm} {u q : Bool} {k a : ℕ} {s : St}

theorem tru_sg {i j k : Nm} : Tru (val cup K U pt) (sgL i j k) ↔ sgn cup (pt i) (pt j) (pt k) := by
  have s1 := fun a b c : P => sg_swap (cup := cup) a b c
  have s2 := fun a b c : P => sg_swap' (cup := cup) a b c
  unfold sgL
  split_ifs <;> simp only [tru_pos, val]
  · rw [s2]
  · rw [s1, s2]
  · rw [s1]
  · rw [s2, s1]
  · rw [s1, s2, s1]

namespace Two

variable (D : Two cup K U Z) (hpt : ∀ x ∈ K, pt (nm cup K U x) = x)

include hpt in
theorem of_occ (h : Occ cup K U i) : pt i ∈ K ∧ nm cup K U (pt i) = i := by
  obtain ⟨x, hx, rfl⟩ := h
  rw [hpt x hx]
  exact ⟨hx, rfl⟩

include D

theorem inj {x y : P} (hx : x ∈ K) (hy : y ∈ K) (h : nm cup K U x = nm cup K U y) : x = y := by
  unfold nm at h
  split_ifs at h with h1 h2 h2
  · exact lab_inj D.low h1 h2 (congrArg Prod.snd h)
  · exact absurd (congrArg Prod.fst h) (by simp)
  · exact absurd (congrArg Prod.fst h) (by simp)
  · exact lab_inj (P := Pᵒᵈ) D.high (D.cover x hx h1) (D.cover y hy h2) (congrArg Prod.snd h)

/-- Every name has its point. -/
theorem exists_pt (h : K.Nonempty) : ∃ pt : Nm → P, ∀ x ∈ K, pt (nm cup K U x) = x := by
  classical
  obtain ⟨x0, _⟩ := h
  refine ⟨fun s => if h : ∃ x ∈ K, nm cup K U x = s then h.choose else x0, fun x hx => ?_⟩
  have h : ∃ y ∈ K, nm cup K U y = nm cup K U x := ⟨x, hx, rfl⟩
  simp only [h, dite_eq_left]
  exact D.inj h.choose_spec.1 hx h.choose_spec.2

include hpt

theorem occ_low (h : Occ cup K U (false, s)) : pt (false, s) ∈ U ∧ lbl cup K (pt (false, s)) = s := by
  have h1 := (of_occ hpt h).2
  unfold nm at h1
  split_ifs at h1 with h2
  · exact ⟨h2, congrArg Prod.snd h1⟩
  · exact absurd (congrArg Prod.fst h1) (by simp)

theorem occ_high (h : Occ cup K U (true, s)) : pt (true, s) ∈ Z ∧ lbl (P := Pᵒᵈ) (Heptagon.rev cup) K (pt (true, s)) = s := by
  obtain ⟨h0, h1⟩ := of_occ hpt h
  unfold nm at h1
  split_ifs at h1 with h2
  · exact absurd (congrArg Prod.fst h1) (by simp)
  · exact ⟨D.cover _ h0 h2, congrArg Prod.snd h1⟩

theorem h_low (h : Occ cup K U (false, s)) (ha : 1 ≤ a) : s.h a = ht cup K a (pt (false, s)) := by
  obtain ⟨h1, h2⟩ := D.occ_low hpt h
  conv_lhs => rw [← h2]
  exact h_lab D.low h1 ha

theorem h_high (h : Occ cup K U (true, s)) (ha : 1 ≤ a) : s.h a = ht (P := Pᵒᵈ) (Heptagon.rev cup) K a (pt (true, s)) := by
  obtain ⟨h1, h2⟩ := D.occ_high hpt h
  conv_lhs => rw [← h2]
  exact h_lab (P := Pᵒᵈ) D.high h1 ha

theorem may_of_lt (h : Lt cup K U pt i j) : may i j = true := by
  obtain ⟨h1, h2, h3⟩ := h
  have m1 := (of_occ hpt h1).1
  have m2 := (of_occ hpt h2).1
  obtain ⟨_ | _, s⟩ := i <;> obtain ⟨_ | _, t⟩ := j
  · obtain ⟨a1, a2⟩ := D.occ_low hpt h1
    obtain ⟨b1, b2⟩ := D.occ_low hpt h2
    have := fe_low D.low a1 b1 h3
    rwa [a2, b2] at this
  · rfl
  · obtain ⟨a1, a2⟩ := D.occ_high hpt h1
    obtain ⟨b1, b2⟩ := D.occ_low hpt h2
    have c1 := lab_ne_zero D.low b1 m1 h3
    have c2 := lab_ne_zero (P := Pᵒᵈ) D.high a1 m2 h3
    rw [b2] at c1
    rw [a2] at c2
    simp only [may, c1, c2, Bool.not_false, Bool.and_self]
  · obtain ⟨a1, a2⟩ := D.occ_high hpt h1
    obtain ⟨b1, b2⟩ := D.occ_high hpt h2
    have := fe_low (P := Pᵒᵈ) D.high b1 a1 h3
    rwa [a2, b2] at this

theorem tru_lt : Tru (val cup K U pt) (ltL i j) ↔ Lt cup K U pt i j := by
  unfold ltL
  split_ifs with h
  · exact Iff.rfl
  · exact iff_of_false id fun h1 => h (D.may_of_lt hpt h1)

theorem one_le (h : Lt cup K U pt i j) : 1 ≤ rkv cup K q u (pt i) (pt j) := by
  have m1 := (of_occ hpt h.1).1
  have m2 := (of_occ hpt h.2.1).1
  cases q
  · exact one_le_R m1 m2 h.2.2
  · exact one_le_R (P := Pᵒᵈ) m2 m1 h.2.2

theorem le_top (h : Lt cup K U pt i j) : rkv cup K q u (pt i) (pt j) ≤ top q i j := by
  obtain ⟨h1, h2, h3⟩ := h
  cases q
  · obtain ⟨_ | _, t⟩ := j
    · exact D.low.R_le (D.occ_low hpt h2).1
    · exact D.low.bal.R_le
  · obtain ⟨_ | _, t⟩ := i
    · exact D.high.bal.R_le
    · exact Low.R_le (P := Pᵒᵈ) D.high (D.occ_high hpt h1).1

theorem tru_rk (_ : 1 ≤ k) : Tru (val cup K U pt) (rkL q u i j k) ↔ Lt cup K U pt i j ∧ k ≤ rkv cup K q u (pt i) (pt j) := by
  unfold rkL
  split_ifs with h h'
  · refine ⟨fun h1 => ⟨h1, ?_⟩, fun h1 => h1.1⟩
    exact (Nat.le_of_ble_eq_true h').trans (D.one_le hpt h1)
  · exact Iff.rfl
  · refine iff_of_false id fun h1 => h ?_
    rw [Bool.and_eq_true]
    exact ⟨D.may_of_lt hpt h1.1, Nat.ble_eq_true_of_le (h1.2.trans (D.le_top hpt h1.1))⟩

theorem tru_rk' : Tru (val cup K U pt) (rkL q u i j (k + 1)) ↔ Lt cup K U pt i j ∧ k + 1 ≤ rkv cup K q u (pt i) (pt j) := D.tru_rk hpt (by omega)

/-! ### The clause groups -/

theorem order_ok : AllC (val cup K U pt) (orderC i j) := by
  unfold orderC
  by_cases hst : i = j
  · rw [ite_eq_left hst]
    exact allC_nil.2 trivial
  rw [ite_eq_right hst]
  refine allC_append.2 ⟨?_, ?_⟩
  · simp only [allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, D.tru_lt hpt, tru_pos, tru_neg, val, or_false, and_true]
    refine ⟨not_or_of_imp fun h => h.1, not_or_of_imp fun h => h.2.1, ?_, ?_⟩
    · by_contra! h
      exact lt_asymm h.1.2.2 h.2.2.2
    · by_contra! h
      obtain ⟨o1, o2, h3, h4⟩ := h
      rcases lt_trichotomy (pt i) (pt j) with h5 | h5 | h5
      · exact h3 ⟨o1, o2, h5⟩
      · exact hst (by rw [← (of_occ hpt o1).2, ← (of_occ hpt o2).2, h5])
      · exact h4 ⟨o2, o1, h5⟩
  · simp only [allC_map, goodC_cons, goodC_nil, tru_not, D.tru_lt hpt, or_false]
    intro r _
    by_contra! h
    exact h.2.2 ⟨h.1.1, h.2.1.2.1, h.1.2.2.trans h.2.1.2.2⟩

theorem rank_ok : AllC (val cup K U pt) (rankC i j) := by
  unfold rankC
  simp only [allC_flatMap, allC_map, goodC_cons, goodC_nil, tru_not, D.tru_rk' hpt, or_false]
  intro q _ u _ k _
  by_contra! h
  have := h.2 h.1.1
  omega

theorem label_ok : AllC (val cup K U pt) (labelC l o) := by
  unfold labelC
  simp only [allC_flatMap]
  intro a _
  obtain ⟨_ | _, s⟩ := l
  · simp only [rkS, rkO, ltO, Bool.false_eq_true, ite_false, allC_cons, goodC_cons, goodC_nil, tru_not, D.tru_rk' hpt, or_false]
    refine ⟨?_, ?_⟩
    · by_contra! h
      obtain ⟨⟨h2, h3⟩, _, h4⟩ := h
      have h5 := le_ht (cup := cup) (x := pt (false, s)) (of_occ hpt h2.1).1 h3
      rw [D.h_low hpt h2.2.1 (by omega)] at h4
      exact absurd (h4.trans h5) (by omega)
    · split_ifs with h0
      swap
      · exact allC_nil.2 trivial
      simp only [allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, D.tru_lt hpt, D.tru_rk' hpt, or_false, and_true]
      by_contra! h
      obtain ⟨h2, h3, h4⟩ := h
      have h3 := h3 h2
      have h4 := h4 h2
      rw [D.h_low hpt h2.1 (by omega)] at h0 h4
      rcases out_edge D.low.bal (of_occ hpt h2.2.1).1 h2.2.2 h0 with h5 | h5
      · exact absurd h5 (not_le.2 h3)
      · exact absurd h5 (not_le.2 h4)
  · simp only [rkS, rkO, ltO, ite_true, allC_cons, goodC_cons, goodC_nil, tru_not, D.tru_rk' hpt, or_false]
    refine ⟨?_, ?_⟩
    · by_contra! h
      obtain ⟨⟨h2, h3⟩, _, h4⟩ := h
      have h5 := le_ht (P := Pᵒᵈ) (cup := Heptagon.rev cup) (x := pt (true, s)) (of_occ hpt h2.2.1).1 h3
      rw [D.h_high hpt h2.1 (by omega)] at h4
      exact absurd (h4.trans h5) (by omega)
    · split_ifs with h0
      swap
      · exact allC_nil.2 trivial
      simp only [allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, D.tru_lt hpt, D.tru_rk' hpt, or_false, and_true]
      by_contra! h
      obtain ⟨h2, h3, h4⟩ := h
      have h3 := h3 h2
      have h4 := h4 h2
      rw [D.h_high hpt h2.2.1 (by omega)] at h0 h4
      rcases out_edge (P := Pᵒᵈ) D.high.bal (of_occ hpt h2.1).1 h2.2.2 h0 with h5 | h5
      · exact absurd h5 (not_le.2 h3)
      · exact absurd h5 (not_le.2 h4)

theorem nm_mem {x : P} (hx : x ∈ K) : nm cup K U x ∈ names := by
  unfold nm names
  rw [List.mem_append, List.mem_map, List.mem_map]
  split_ifs with h
  · exact .inl ⟨_, lab_mem D.low h, rfl⟩
  · exact .inr ⟨_, lab_mem (P := Pᵒᵈ) D.high (D.cover x hx h), rfl⟩

theorem corner_ok : AllC (val cup K U pt) (cornerC l) := by
  unfold cornerC
  simp only [allC_flatMap]
  intro a _
  split_ifs with h0
  · exact allC_nil.2 trivial
  rw [not_or] at h0
  have h1 : 1 ≤ l.2.h (a + 1) := Nat.one_le_iff_ne_zero.2 h0.1
  obtain ⟨_ | _, s⟩ := l
  · have h1' : 1 ≤ s.h (a + 1) := h1
    simp only [rkS, Bool.false_eq_true, ite_false, allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_neg, val, D.tru_rk' hpt, D.tru_rk hpt h1', or_false,
      and_true]
    refine ⟨?_, fun s _ => ⟨not_or_of_imp fun h => ⟨h.1, h.2.1⟩, not_or_of_imp fun h => ⟨h.1, h.2.2⟩⟩⟩
    refine or_iff_not_imp_left.2 fun h => ?_
    have h := not_not.1 h
    have m1 := (of_occ hpt h).1
    have e := D.h_low hpt h (show 1 ≤ a + 1 by omega)
    obtain ⟨w, hw, h5, h6⟩ := ht_spec (e ▸ h1')
    have h7 : Lt cup K U pt (nm cup K U w) (false, s) := ⟨⟨w, hw, rfl⟩, h, by
      rw [hpt w hw]
      exact (R_mem (show 1 ≤ R cup K false w (pt (false, s)) by omega)).2.2⟩
    have h8 : a + 1 ≤ rkv cup K false false (pt (nm cup K U w)) (pt (false, s)) := by rwa [hpt w hw]
    have h9 : s.h (a + 1) ≤ rkv cup K false true (pt (nm cup K U w)) (pt (false, s)) := by
      rw [hpt w hw, e]; exact h6.ge
    refine ⟨_, List.mem_map.2 ⟨nm cup K U w, List.mem_filter.2 ⟨D.nm_mem hpt hw, ?_⟩, rfl⟩, ⟨h7, h8, h9⟩⟩
    rw [Bool.and_eq_true, not_isFalse ((D.tru_rk' hpt).2 ⟨h7, h8⟩), not_isFalse ((D.tru_rk hpt h1').2 ⟨h7, h9⟩)]
    exact ⟨rfl, rfl⟩
  · have h1' : 1 ≤ s.h (a + 1) := h1
    simp only [rkS, ite_true, allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_neg, val, D.tru_rk' hpt, D.tru_rk hpt h1', or_false, and_true]
    refine ⟨?_, fun s _ => ⟨not_or_of_imp fun h => ⟨h.1, h.2.1⟩, not_or_of_imp fun h => ⟨h.1, h.2.2⟩⟩⟩
    refine or_iff_not_imp_left.2 fun h => ?_
    have h := not_not.1 h
    have m1 := (of_occ hpt h).1
    have e := D.h_high hpt h (show 1 ≤ a + 1 by omega)
    obtain ⟨w, hw, h5, h6⟩ := ht_spec (P := Pᵒᵈ) (e ▸ h1')
    have h7 : Lt cup K U pt (true, s) (nm cup K U w) := ⟨h, ⟨w, hw, rfl⟩, by
      rw [hpt w hw]
      exact (R_mem (P := Pᵒᵈ) (show 1 ≤ R (P := Pᵒᵈ) (Heptagon.rev cup) K false w (pt (true, s)) by omega)).2.2⟩
    have h8 : a + 1 ≤ rkv cup K true false (pt (true, s)) (pt (nm cup K U w)) := by rwa [hpt w hw]
    have h9 : s.h (a + 1) ≤ rkv cup K true true (pt (true, s)) (pt (nm cup K U w)) := by
      rw [hpt w hw, e]; exact h6.ge
    refine ⟨_, List.mem_map.2 ⟨nm cup K U w, List.mem_filter.2 ⟨D.nm_mem hpt hw, ?_⟩, rfl⟩, ⟨h7, h8, h9⟩⟩
    rw [Bool.and_eq_true, not_isFalse ((D.tru_rk' hpt).2 ⟨h7, h8⟩), not_isFalse ((D.tru_rk hpt h1').2 ⟨h7, h9⟩)]
    exact ⟨rfl, rfl⟩

theorem grow_ok : AllC (val cup K U pt) (growC x y z) := by
  unfold growC
  simp only [allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, tru_col, tru_sg, D.tru_lt hpt, D.tru_rk' hpt, or_false, and_true]
  intro u _ k hk
  have hk := List.mem_range.1 hk
  rw [D.tru_rk hpt (by omega : 1 ≤ 4 - k)]
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
    have h6 := D.low.bal.step (u := u) (one_le_R (of_occ hpt h2.1).1 (of_occ hpt h2.2.1).1 h2.2.2) (of_occ hpt h4.2.1).1 h4.2.2 ((sgn_col h2.2.2 h4.2.2).1 h1)
    have h7 : _ < _ := h5 h4
    unfold rkv at h3 h7
    simp only [Bool.false_eq_true, ite_false] at h3 h7
    omega
  · by_contra! h
    obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
    have h6 := D.high.bal.step (u := u) (one_le_R (P := Pᵒᵈ) (of_occ hpt h2.2.1).1 (of_occ hpt h2.1).1 h2.2.2) (of_occ hpt h4.1).1 h4.2.2
      ((col_rev u _ _ _).2 ((sgn_col h4.2.2 h2.2.2).1 h1))
    have h7 : _ < _ := h5 h4
    unfold rkv at h3 h7
    simp only [ite_true] at h3 h7
    omega
  · by_contra! h
    obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
    have h6 := glue D.low.bal D.high.bal _ _ _ _ (of_occ hpt h2.1).1 (of_occ hpt h2.2.1).1 (of_occ hpt h4.2.1).1 h2.2.2 h4.2.2
      ((sgn_col h2.2.2 h4.2.2).1 h1) le_rfl
    unfold rkv at h3 h5
    simp only [Bool.false_eq_true, ite_false, ite_true] at h3 h5
    omega

omit hpt in
/-- A cap with 5 points and a cup with 4, or the other way, have no common ends. -/
theorem no_nine {p r : P} {m : ℕ} (h1 : Cc (col cup false) K (9 - m) p r) (h2 : Cc cup K m p r) (h3 : 2 ≤ m) (h9 : m ≤ 9) : False := by
  have h0 := h2.lt h3
  obtain ⟨B, hB, hc, hn, b1, b2, b3⟩ := h1
  obtain ⟨A, hA, hc', hn', a1, a2, a3⟩ := h2
  have := D.seven A hA B hB hc' (isCap_col.1 hc) _ _ h0 a1 a2 b1 b2 a3 b3
  omega

omit hpt in
/-- A chain with `m` points gives the literal for its ends. -/
theorem end_ok {m : ℕ} (h : Cc (col cup u) K m (pt i) (pt j)) (h7 : m ≤ 7) : Tru (val cup K U pt) (endL u m i j) := by
  unfold endL
  cases u
  · simp only [Bool.false_eq_true, ite_false, tru_neg, val]
    exact fun h2 => D.no_nine (m := 9 - m) (by rwa [show 9 - (9 - m) = m by omega]) h2 (by omega) (by omega)
  · simp only [ite_true, tru_pos, val]
    obtain ⟨A, hA, hc, h'⟩ := h
    exact ⟨A, hA, fun a ha b hb c hd h1 h2 => by simpa [col] using hc a ha b hb c hd h1 h2, h'⟩

theorem chain_ok : AllC (val cup K U pt) (chainC x y z) := by
  classical
  unfold chainC
  simp only [allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_neg, val, or_false, and_true, D.tru_rk hpt (by norm_num : 1 ≤ 3)]
  intro u _
  refine ⟨not_or_of_imp fun h => ⟨⟨h.1, h.2.1, h.2.2.lt'⟩, ?_⟩, not_or_of_imp fun h => D.end_ok h.2.2.toCc (by norm_num)⟩
  exact h.2.2.rk (n := 3)

theorem path_ok : AllC (val cup K U pt) (pathC x y z w) := by
  classical
  have hr := D.low.bal.rule
  unfold pathC
  simp only [allC_flatMap, allC_cons, allC_nil, goodC_cons, goodC_nil, tru_not, tru_col, tru_sg, D.tru_lt hpt, tru_pos, tru_neg, val, or_false, and_true]
  intro u _
  constructor
  · by_contra! h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine h6 h2.2.1 h3.2.1 ?_
    exact Ch.four (hr.col u) (of_occ hpt h1.1).1 (of_occ hpt h1.2.1).1 (of_occ hpt h2.2.1).1 (of_occ hpt h3.2.1).1 h1.2.2 h2.2.2 h3.2.2
      ((sgn_col h1.2.2 h2.2.2).1 h4) ((sgn_col h2.2.2 h3.2.2).1 h5)
  · by_contra h
    simp only [not_or, not_not] at h
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
    have h7 := h3.extend (hr.col u) (of_occ hpt h4.2.1).1 h4.2.2 ((sgn_col h3.lt' h4.2.2).1 h5)
    have h8 : 4 ≤ rkv cup K false u (pt z) (pt w) := h7.rk (n := 4)
    rw [not_isFalse ((D.tru_rk hpt (by norm_num : 1 ≤ 4)).2 ⟨h4, h8⟩), ite_eq_right (by decide)] at h6
    exact h6 (D.end_ok h7.toCc (by norm_num))

theorem turn_ok : AllC (val cup K U pt) (turnC x y) := by
  unfold turnC
  split_ifs
  · simp only [allC_flatMap, allC_append]
    exact fun z _ => ⟨⟨D.grow_ok hpt, D.chain_ok hpt⟩, fun w _ => D.path_ok hpt⟩
  · exact allC_nil.2 trivial

end Two

end Heptagon.UZ

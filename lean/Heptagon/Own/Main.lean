module

public import Heptagon.Own.Pieces
public import Heptagon.Signed44.AnyBound

/-!
# If the pieces of the 43-point formula are refuted: at most 42 points

`bound25`: if the formula `c26.base` is unsatisfiable, a set without a 5-cap, a 6-cup and a convex heptagon has at most 25 points. `rows43`: with it, at most 25 points of a set of the
class `c43` lie in each of the four rows. `keptBound_42`: if every piece of `c43` is refuted as well, a set without a 6-cap, a 6-cup and a
convex heptagon has at most 42 points.
-/

@[expose] public section

open Finset

namespace Heptagon.Own

open FourCap Cover22 Heptagon.Cnf

variable {P : Type} [LinearOrder P] {C : Cf} {cup : P → P → P → Prop} {K : Finset P} {x : P}

/-! ### Cups and caps exchanged -/

theorem col_neg (u : Bool) : col (neg cup) u = col cup (!u) := by
  funext a b c
  cases u <;> simp [col, neg]

theorem R_neg (u : Bool) {x y : P} : R (neg cup) K u x y = R cup K (!u) x y := by
  have h := col_neg (cup := cup) u
  unfold R
  generalize col (neg cup) u = c at h ⊢
  subst h
  rfl

theorem le_ht_neg {a b : ℕ} (hb : 1 ≤ b) (h : b ≤ ht cup K a x) : a ≤ ht (neg cup) K b x := by
  obtain ⟨w, hw, h1, h2⟩ := ht_spec (hb.trans h)
  have h3 : b ≤ R (neg cup) K false w x := by rw [R_neg]; exact h.trans h2.ge
  have h4 : a ≤ R (neg cup) K true w x := by rw [R_neg]; exact h1
  exact h4.trans (le_ht hw h3)

theorem neg_neg' : neg (neg cup) = cup := by
  funext a b c
  exact propext not_not

theorem le_ht_neg_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : b ≤ ht cup K a x ↔ a ≤ ht (neg cup) K b x :=
  ⟨le_ht_neg hb, fun h => by have := le_ht_neg ha h; rwa [neg_neg'] at this⟩

theorem countP_range_lt {m n : ℕ} (h : m ≤ n) : (List.range n).countP (fun i => decide (i < m)) = m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.countP_append, List.countP_eq_length.2 (by simp), List.countP_eq_zero.2 (by simp), List.length_range, add_zero]

theorem IsCap.neg' {A : Finset P} : IsCap (neg cup) A ↔ IsCup cup A := by
  unfold IsCap IsCup neg
  simp only [not_not]

/-- The class with `ca = cb` is closed under the exchange. -/
theorem Pic.neg (G : Pic C cup K) (h : C.ca = C.cb) : Pic C (neg cup) K where
  rule := neg_rule G.rule
  cups := fun A hA hc => by rw [← h]; exact G.caps A hA hc
  caps := fun A hA hc => by rw [h]; exact G.cups A hA (IsCap.neg'.1 hc)
  seven := fun A hA B hB hc hc' a z haz h1 h2 h3 h4 h5 h6 => by
    rw [add_comm]
    exact G.seven B hB A hA (IsCap.neg'.1 hc') hc a z haz h3 h4 h1 h2 h6 h5

theorem Pic.lab_neg (G : Pic C cup K) (h : C.ca = C.cb) (x : P) : lab C (FourCap.neg cup) K x = (lab C cup K x).tr C.cb := by
  unfold lab St.tr
  rw [← h]
  refine List.map_congr_left fun b _ => ?_
  rw [List.countP_map]
  have h1 : ht (FourCap.neg cup) K (b + 1) x ≤ C.ca := by rw [h]; exact (G.neg h).ht_le
  conv_lhs => rw [← countP_range_lt h1]
  refine List.countP_congr fun a _ => ?_
  simp only [Function.comp, decide_eq_true_eq]
  rw [← Nat.succ_le_iff, ← Nat.succ_le_iff (n := ht cup K (a + 1) x)]
  exact (le_ht_neg_iff (by omega) (by omega)).symm

/-! ### The rows -/

/-- A chain of five points without a last edge of rank 4. -/
theorem noCup_five {u : Bool} {S : Finset P} (hS : S ⊆ K) (h : ∀ x ∈ S, ∀ w ∈ K, R cup K u w x < 4) : NoCup (col cup u) 5 S := by
  classical
  intro A hA hc hn
  obtain ⟨p, y, hT⟩ := exists_tail (A := A) (by omega)
  have h1 : 4 ≤ R cup K u p y := by
    unfold R
    exact le_rk ⟨A, hA.trans hS, hc, hn, hT⟩
  exact absurd (h y (hA hT.2.1) p (hS (hA hT.1))) (not_lt.2 h1)

/-- Points where a chain of five points of colour `u` ends contain no chain of five points of the other colour. -/
theorem Pic.noCup_five' (G : Pic C cup K) (h4 : ∀ u, C.top u = 4) {u : Bool} {S : Finset P} (hS : S ⊆ K)
    (h : ∀ x ∈ S, ∃ w ∈ K, 4 ≤ R cup K u w x) : NoCup (col cup !u) 5 S := by
  intro A hA hc hn
  obtain ⟨y, hy, hy'⟩ := exists_first (card_pos.1 (by omega : 0 < #A))
  obtain ⟨z, hz, hz'⟩ := exists_first (card_pos.1 (by rw [card_erase_of_mem hy]; omega : 0 < #(A.erase y)))
  have hzA := mem_of_mem_erase hz
  have hyz : y < z := lt_of_le_of_ne (hy' z hzA) (ne_of_mem_erase hz).symm
  obtain ⟨w, hw, h1⟩ := h y (hA hy)
  have hwy := (R_mem (show 1 ≤ R cup K u w y by omega)).2.2
  by_cases h2 : col cup u w y z
  · have h3 := G.R_step hw (hS (hA hy)) (hS (hA hzA)) hwy hyz h2
    have h5 := G.R_le (u := u) (x := y) (y := z)
    rw [h4] at h5
    omega
  · have h3 : col cup (!u) w y z := by
      unfold col at h2 ⊢
      cases u <;> simp_all
    have hwA : w ∉ A := fun h => absurd hwy (not_lt.2 (hy' w h))
    refine G.no (!u) (insert w A) (insert_subset hw (hA.trans hS)) (hc.insert_front (G.rule.col _) hy hzA hyz hwy (fun d hd => ?_) h3) ?_
    · exact or_iff_not_imp_left.2 fun h => hz' d (mem_erase.2 ⟨h, hd⟩)
    · rw [card_insert_of_notMem hwA, hn, h4]

/-- At most 25 points without a 5-cap, a 6-cup and a convex heptagon. -/
def Bound25 : Prop :=
  ∀ (P : Type) [LinearOrder P] (cup : P → P → P → Prop) (K : Finset P),
    FourPointRule cup → NoCup cup 6 K → NoCap cup 5 K → NoSeven cup K → #K ≤ 25

theorem noSeven_mono {S : Finset P} (h : NoSeven cup K) (hS : S ⊆ K) : NoSeven cup S :=
  fun A hA B hB => h A (hA.trans hS) B (hB.trans hS)

/-- **Each row has at most 25 points.** -/
theorem rows43 (hB : Bound25) (G : Pic c43 cup K) (hK : #K = 43) : Rows c43 cup K := by
  have h4 : ∀ u, c43.top u = 4 := fun u => by cases u <;> rfl
  -- a set of the class without a chain of five points of one colour
  have key : ∀ (u : Bool) (S : Finset P), S ⊆ K → NoCup (col cup u) 5 S → #S ≤ 25 := fun u S hS h => by
    cases u
    · exact hB P cup S G.rule (fun A hA => G.cups A (hA.trans hS)) (fun A hA hc => h A hA (isCap_col.2 hc)) (noSeven_mono G.seven hS)
    · exact hB P (neg cup) S (neg_rule G.rule) (fun A hA hc => G.caps A (hA.trans hS) hc) (fun A hA hc => noCup_true.1 h A hA (IsCap.neg'.1 hc))
        (noSeven_mono (G.neg rfl).seven hS)
  have key' : ∀ (u : Bool) (S : Finset P), S ⊆ K → (∀ x ∈ S, ∃ w ∈ K, 4 ≤ R cup K u w x) → #S ≤ 25 := fun u S hS h =>
    key _ S hS (G.noCup_five' h4 hS h)
  refine rows_of_card G (by decide +kernel) (by omega) hK (fun R hR => ?_) (by decide)
  obtain rfl : 25 = R := by simpa [c43] using hR
  refine ⟨key true _ (filter_subset _ _) (noCup_five (filter_subset _ _) fun x hx w hw => ?_),
    key' false _ (filter_subset _ _) fun x hx => ?_,
    key false _ (filter_subset _ _) (noCup_five (filter_subset _ _) fun x hx w hw => ?_),
    key' true _ (filter_subset _ _) fun x hx => ?_⟩
  · have h1 : ht cup K 1 x < 4 := (mem_filter.1 hx).2
    by_contra! h2
    have h3 := R_mem (show 1 ≤ R cup K true w x by omega)
    have := le_ht (cup := cup) hw (one_le_R (cup := cup) (u := false) h3.1 h3.2.1 h3.2.2)
    omega
  · obtain ⟨w, hw, h1, _⟩ := ht_spec (mem_filter.1 hx).2
    exact ⟨w, hw, h1⟩
  · have h1 : ht cup K 4 x = 0 := (mem_filter.1 hx).2
    by_contra! h2
    have h3 := R_mem (show 1 ≤ R cup K false w x by omega)
    have := le_ht (cup := cup) hw h2
    have := one_le_R (cup := cup) (u := true) h3.1 h3.2.1 h3.2.2
    omega
  · have h1 : ht cup K 1 x = 4 := (mem_filter.1 hx).2
    obtain ⟨w, hw, _, h2⟩ := ht_spec (cup := cup) (K := K) (a := 1) (x := x) (by omega)
    exact ⟨w, hw, by omega⟩

/-! ### The bounds -/

theorem noCup_mono {S : Finset P} {n : ℕ} (h : NoCup cup n K) (hS : S ⊆ K) : NoCup cup n S := fun A hA => h A (hA.trans hS)

theorem noCap_mono {S : Finset P} {n : ℕ} (h : NoCap cup n K) (hS : S ⊆ K) : NoCap cup n S := fun A hA => h A (hA.trans hS)

/-- **At most 25 points**, if one formula is unsatisfiable. -/
theorem bound25 (h : Unsat c26.base) : Bound25 := by
  intro P _ cup K hr h6 h5 h7
  by_contra! hK
  obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hK)
  have G : Pic c26 cup S := ⟨hr, noCup_mono h6 hS, noCap_mono h5 hS, noSeven_mono h7 hS⟩
  have Q : Rows c26 cup S := rows_of_card G (by decide +kernel) (by omega) hc (fun R hR => by simp [c26] at hR) (by decide)
  obtain ⟨pt, hpt⟩ := exists_pt G (card_pos.1 (by omega))
  exact not_unsatC (base_ok G hpt Q (by decide)) h

/-- The labels of the last three points are the labels of a piece, if `Cf.first` holds. -/
theorem mem_pieces (G : Pic C cup K) (Q : Rows C cup K) (hK : #K = C.n) (h1 : 1 ≤ C.ca) {a b c : P} (h : Tops K [] [a, b, c])
    (hf : C.first ([a, b, c].map (lab C cup K)) = true) : [a, b, c].map (lab C cup K) ∈ C.pieces := by
  have t1 : Tops K [] ([] ++ [a]) := ⟨h.1, h.2.1, h.2.2.1, trivial⟩
  have t2 : Tops K [] ([a] ++ [b]) := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, trivial⟩
  have t3 : Tops K [] ([a, b] ++ [c]) := h
  unfold Cf.pieces
  refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨_, G.mem_kids Q hK h1 t1, List.mem_flatMap.2 ⟨_, G.mem_kids Q hK h1 t2, G.mem_kids Q hK h1 t3⟩⟩, hf⟩

/-- **At most 42 points** without a 6-cup, a 6-cap and a convex heptagon, if the formula for 26 points and all pieces of the formula for 43 points
are refuted. -/
theorem keptBound_42 (h26 : Unsat c26.base) (h43 : ∀ X ∈ c43.pieces, c43.Closed X) : KeptBound 42 := by
  intro P _ cup K hr h6 h6' h7
  by_contra! hK
  obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hK)
  have hB := bound25 h26
  have G : Pic c43 cup S := ⟨hr, noCup_mono h6 hS, noCap_mono h6' hS, noSeven_mono h7 hS⟩
  have G' : Pic c43 (neg cup) S := G.neg rfl
  have Q := rows43 hB G hc
  have Q' := rows43 hB G' hc
  obtain ⟨a, ha⟩ := Tops.exists_snoc (K := S) (T := []) trivial (by rw [hc]; simp)
  obtain ⟨b, hb⟩ := ha.exists_snoc (by rw [hc]; simp)
  obtain ⟨c, hT⟩ := hb.exists_snoc (by rw [hc]; simp)
  change Tops S [] [a, b, c] at hT
  by_cases h1 : c43.first ([a, b, c].map (lab c43 cup S)) = true
  · exact G.not_closed Q hc (by decide) (h43 _ (mem_pieces G Q hc (by decide) hT h1)) _ hT rfl
  -- otherwise with cups and caps exchanged
  have h2 : c43.first ([a, b, c].map (lab c43 (neg cup) S)) = true := by
    by_contra h2
    unfold Cf.first at h1 h2
    rw [Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq, List.map_map, List.map_map] at h1 h2
    have e1 : ((fun x : St => (x.tr c43.cb).code) ∘ lab c43 cup S) = St.code ∘ lab c43 (neg cup) S := by
      funext x
      simp only [Function.comp, G.lab_neg rfl]
    have e2 : ((fun x : St => (x.tr c43.cb).code) ∘ lab c43 (neg cup) S) = St.code ∘ lab c43 cup S := by
      funext x
      simp only [Function.comp, ← G'.lab_neg rfl, neg_neg']
    rw [e1] at h1
    rw [e2] at h2
    exact List.lt_asymm h1 h2
  exact G'.not_closed Q' hc (by decide) (h43 _ (mem_pieces G' Q' hc (by decide) hT h2)) _ hT rfl

end Heptagon.Own

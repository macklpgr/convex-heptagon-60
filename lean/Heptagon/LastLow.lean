module

public import Heptagon.Own.Label

/-!
# The last of the most points without a `(k-2)`-cup and a `(k-2)`-cap starts no 5-cap

`n = k - 4`. `Q` has no cup and no cap of `k - 1 = n + 3` points, and no cup and cap with common ends that form a
convex polygon with `k` or more points (`NoGon`, common ends counted twice). `X ⊆ Q` has no cup and no cap of `k - 2 = n + 2` points.

* `card_le_choose`: `X` has at most `C(2n, n)` points.
* `last_no_cup`, `last_no_cap`: if it has exactly `C(2n, n)` points, `n ≥ 3`, then its last point starts no cup and no cap of 5 points in `Q`.

* `last_no_long_cup`, `last_no_long_cap`: Corollary 2 there, with other points before that do end a cup of `k - 2` points.

For `k = 7`: 20 points without a 5-cup and a 5-cap; the last one starts no 5-cap. This is the statement S20_0, there proved by a certificate; Corollary 2 contains S23_3 (by that text; the published formulas are not compared here).

The label of a point is that of `Heptagon.Own`: `ht a x` is the largest number of edges of a cup that ends with an edge `w, x` with which a cap of at least `a` edges ends. In
`X` it takes each decreasing list of `n` numbers `≤ n` at most once. The proof uses `2n + 2` of the points: `D i`, `F i` and `B`.
-/

@[expose] public section

open Finset

namespace Heptagon.LastLow

open FourCap Cover22 Own

variable {P : Type} [LinearOrder P]

/-- No cup and cap with common ends and together at least `k + 2` points (the ends counted twice). -/
def NoGon (cup : P → P → P → Prop) (k : ℕ) (Q : Finset P) : Prop :=
  ∀ A ⊆ Q, ∀ B ⊆ Q, IsCup cup A → IsCap cup B → ∀ a z, a < z → a ∈ A → z ∈ A → a ∈ B → z ∈ B →
    (∀ v ∈ A, a ≤ v ∧ v ≤ z) → (∀ v ∈ B, a ≤ v ∧ v ≤ z) → #A + #B ≤ k + 1

/-- No cup and no cap of `k - 1` points and no convex polygon with `k` points; `n = k - 4`. -/
structure Balanced (n : ℕ) (cup : P → P → P → Prop) (Q : Finset P) : Prop where
  rule : FourPointRule cup
  cups : NoCup cup (n + 3) Q
  caps : NoCap cup (n + 3) Q
  gon : NoGon cup (n + 4) Q

/-- The points of `X` are low in `K`: every chain of `K` that ends there has at most `n` edges. -/
structure Low (n : ℕ) (cup : P → P → P → Prop) (K X : Finset P) : Prop where
  bal : Balanced n cup K
  sub : X ⊆ K
  low : ∀ (u : Bool), ∀ y ∈ X, ∀ x, R cup K u x y ≤ n

variable {n : ℕ} {cup : P → P → P → Prop} {K X Q : Finset P} {u : Bool} {x y z p q : P} {a b : ℕ}

theorem noCup_col {m : ℕ} {S : Finset P} (h1 : NoCup cup m S) (h2 : NoCap cup m S) (u : Bool) : NoCup (col cup u) m S := by
  cases u
  · exact fun A hA hc => h2 A hA (isCap_col.1 hc)
  · exact noCup_true.2 h1

/-- A rank gives a chain with so many points, which ends at `y`. -/
theorem exists_chain (h : b + 1 ≤ R cup K u x y) : ∃ A ⊆ K, IsCup (col cup u) A ∧ #A = b + 2 ∧ y ∈ A ∧ ∀ d ∈ A, d ≤ y := by
  classical
  obtain ⟨A, hA, hc, hn, hT⟩ := rk_spec (c := col cup u) (Q := K) (x := x) (y := y) (Nat.succ_le_of_lt ((Nat.zero_le b).trans_lt h))
  obtain ⟨B, hB1, hB, hB'⟩ := exists_subsuperset_card_eq (s := {y}) (t := A) (n := b + 2) (singleton_subset_iff.2 hT.2.1) (by simp)
    (by rw [hn]; exact Nat.succ_le_succ h)
  exact ⟨B, hB.trans hA, hc.mono hB, hB', singleton_subset_iff.1 hB1, fun d hd => hT.le d (hB hd)⟩

theorem Balanced.step (G : Balanced n cup K) (h1 : 1 ≤ R cup K u x y) (hz : z ∈ K) (h2 : y < z) (h : col cup u x y z) :
    R cup K u x y + 1 ≤ R cup K u y z := by
  classical
  obtain ⟨hx, hy, hxy⟩ := R_mem h1
  exact rk_step (G.rule.col u) hx hy hz hxy h2 h

/-- Every chain of `K` has at most `n + 1` edges. -/
theorem Balanced.R_le (G : Balanced n cup K) : R cup K u x y ≤ n + 1 := by
  by_contra! h
  obtain ⟨A, hA, hc, hn, _⟩ := exists_chain h
  exact noCup_col G.cups G.caps u A hA hc hn

/-- The points of `X` are low if no chain of `n + 2` points of `X` ends there and all points of `K` before them lie in `X'`. -/
theorem Low.of_ends {X' : Finset P} (G : Balanced n cup K) (hXK : X ⊆ K) (hd : ∀ x ∈ X, ∀ y ∈ K, y ≤ x → y ∈ X')
    (h : ∀ (u : Bool), ∀ x ∈ X, ¬ ∃ A ⊆ X', IsCup (col cup u) A ∧ #A = n + 2 ∧ x ∈ A ∧ ∀ d ∈ A, d ≤ x) : Low n cup K X := by
  refine ⟨G, hXK, fun u y hy x => ?_⟩
  by_contra! h1
  obtain ⟨A, hA, hc, hn, hyA, hle⟩ := exists_chain h1
  exact h u y hy ⟨A, fun d hd' => hd y hy d (hA hd') (hle d hd'), hc, hn, hyA, hle⟩

theorem Low.of_down (G : Balanced n cup K) (hXK : X ⊆ K) (hd : ∀ x ∈ X, ∀ y ∈ K, y ≤ x → y ∈ X) (h1 : NoCup cup (n + 2) X) (h2 : NoCap cup (n + 2) X) :
    Low n cup K X :=
  Low.of_ends G hXK hd fun u _ _ ⟨A, hA, hc, hn, _⟩ => noCup_col h1 h2 u A hA hc hn

namespace Low

variable (G : Low n cup K X)

include G

theorem R_le (hy : y ∈ X) : R cup K u x y ≤ n := G.low u y hy x

theorem ht_le (hy : y ∈ X) : ht cup K a y ≤ n := Finset.sup_le fun _ _ => G.R_le hy

theorem ht_zero (hy : y ∈ X) (h : n < a) : ht cup K a y = 0 := by
  by_contra h0
  obtain ⟨w, _, hw, _⟩ := ht_spec (Nat.one_le_iff_ne_zero.2 h0)
  exact absurd (hw.trans (G.R_le hy)) (not_le.2 h)

/-- "Lemma 2". -/
theorem ht_lt (hx : x ∈ K) (hy : y ∈ K) (h : x < y) :
    ht cup K (R cup K false x y) x < R cup K true x y ∧ R cup K true x y ≤ ht cup K (R cup K false x y) y := by
  refine ⟨?_, le_ht hx le_rfl⟩
  by_contra! h1
  have h2 := one_le_R (cup := cup) (u := true) hx hy h
  have h2' := one_le_R (cup := cup) (u := false) hx hy h
  obtain ⟨w, hw, h3, h4⟩ := ht_spec (h2.trans h1)
  by_cases hc : cup w x y
  · have := G.bal.step (u := true) (x := w) (by omega) hy h (by simpa [col] using hc)
    omega
  · have := G.bal.step (u := false) (x := w) (by omega) hy h (by simpa [col] using hc)
    omega

/-- "Lemma 3a": points with the same label are equal. -/
theorem eq_of_ht (hx : x ∈ X) (hy : y ∈ X) (h : ∀ a, 1 ≤ a → a ≤ n → ht cup K a x = ht cup K a y) : x = y := by
  have key : ∀ x ∈ X, ∀ y ∈ X, (∀ a, 1 ≤ a → a ≤ n → ht cup K a x = ht cup K a y) → ¬ x < y := fun x hx y hy h hxy => by
    have h1 := G.ht_lt (G.sub hx) (G.sub hy) hxy
    have h2 := h _ (one_le_R (cup := cup) (u := false) (G.sub hx) (G.sub hy) hxy) (G.R_le hy)
    omega
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd h1 (key x hx y hy h)
  · exact h1
  · exact absurd h1 (key y hy x hx fun a h1 h2 => (h a h1 h2).symm)

/-- "Lemma 3b": the labels differ in the place `a` only. -/
theorem of_differ (hp : p ∈ X) (hq : q ∈ X) (h : ∀ j, 1 ≤ j → j ≤ n → j ≠ a → ht cup K j p = ht cup K j q) (h' : ht cup K a p < ht cup K a q) :
    p < q ∧ R cup K false p q = a ∧ ht cup K a p + 1 ≤ R cup K true p q := by
  have h1 : p < q := by
    rcases lt_trichotomy p q with h1 | rfl | h1
    · exact h1
    · exact absurd h' (lt_irrefl _)
    · have h2 := G.ht_lt (G.sub hq) (G.sub hp) h1
      have h3 := one_le_R (cup := cup) (u := false) (G.sub hq) (G.sub hp) h1
      by_cases h4 : R cup K false q p = a
      · rw [h4] at h2
        omega
      · have := h _ h3 (G.R_le hp) h4
        omega
  have h2 := G.ht_lt (G.sub hp) (G.sub hq) h1
  have h3 := one_le_R (cup := cup) (u := false) (G.sub hp) (G.sub hq) h1
  have h4 : R cup K false p q = a := by
    by_contra h4
    have := h _ h3 (G.R_le hq) h4
    omega
  rw [h4] at h2
  exact ⟨h1, h4, h2.1⟩

end Low

/-! ### All labels occur -/

/-- The label, as a list of `n` numbers. -/
noncomputable def label (n : ℕ) (cup : P → P → P → Prop) (K : Finset P) (x : P) : List ℕ := (List.range n).map fun i => ht cup K (i + 1) x

theorem length_desc (k m : ℕ) : (desc k m).length = (m + k).choose k := by
  induction k generalizing m with
  | zero => simp [desc]
  | succ k ih =>
    rw [desc, List.length_flatMap]
    simp only [List.length_map, ih]
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Nat.sum_range_add_choose]
    rfl

theorem label_get (hb : 1 ≤ b) (hn : b ≤ n) : (label n cup K x)[b - 1]? = some (ht cup K b x) := by
  have h : b - 1 < n := by omega
  simp [label, h, Nat.sub_add_cancel hb]

theorem Low.label_mem (G : Low n cup K X) (hx : x ∈ X) : label n cup K x ∈ desc n n := by
  refine mem_desc.2 ⟨by simp [label], ?_, fun i hi => ?_⟩
  · unfold label
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => ht_anti (by omega)
  · unfold label at hi
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hi
    exact G.ht_le hx

theorem Low.label_inj (G : Low n cup K X) : Set.InjOn (label n cup K) X := fun x hx y hy h => by
  refine G.eq_of_ht hx hy fun a h1 h2 => ?_
  have h3 := label_get (cup := cup) (K := K) (x := x) h1 h2
  rw [h, label_get h1 h2] at h3
  exact (Option.some.inj h3).symm

theorem Low.card_le (G : Low n cup K X) : #X ≤ (2 * n).choose n := by
  classical
  have h := card_le_card_of_injOn (t := (desc n n).toFinset) (label n cup K) (fun x hx => by simpa using G.label_mem hx) G.label_inj
  have h2 := (desc n n).toFinset_card_le
  rw [length_desc, ← two_mul] at h2
  exact h.trans h2

/-- With `C(2n, n)` points every decreasing sequence of `n` numbers `≤ n` is the label of a point. -/
theorem Low.exists_label (G : Low n cup K X) (hX : #X = (2 * n).choose n) (s : ℕ → ℕ) (h1 : ∀ i j, i ≤ j → s j ≤ s i) (h2 : ∀ i, s i ≤ n) :
    ∃ x ∈ X, ∀ a, 1 ≤ a → a ≤ n → ht cup K a x = s a := by
  classical
  have h3 : X.image (label n cup K) = (desc n n).toFinset := by
    refine eq_of_subset_of_card_le (fun l hl => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hl
      simpa using G.label_mem hx
    · rw [card_image_of_injOn G.label_inj, hX, two_mul, ← length_desc]
      exact (desc n n).toFinset_card_le
  have h4 : (List.range n).map (fun i => s (i + 1)) ∈ desc n n := by
    refine mem_desc.2 ⟨by simp, ?_, fun i hi => ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun h => h1 _ _ (by omega)
    · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hi
      exact h2 _
  rw [← List.mem_toFinset, ← h3] at h4
  obtain ⟨x, hx, h5⟩ := mem_image.1 h4
  refine ⟨x, hx, fun a ha ha' => ?_⟩
  have h6 := label_get (cup := cup) (K := K) (x := x) ha ha'
  have h7 : a - 1 < n := by omega
  rw [h5] at h6
  simpa [h7, Nat.sub_add_cancel ha, eq_comm] using h6

/-! ### The theorem -/

/-- Points in order whose consecutive triples have one colour form a chain. -/
theorem exists_ch {c : P → P → P → Prop} (hr : FourPointRule c) (f : ℕ → P) (m : ℕ) (h1 : ∀ i ≤ m + 2, f i ∈ K) (h2 : ∀ i ≤ m + 1, f i < f (i + 1))
    (h3 : ∀ i ≤ m, c (f i) (f (i + 1)) (f (i + 2))) : Ch c K (m + 3) (f 0) (f (m + 1)) (f (m + 2)) := by
  induction m with
  | zero => exact Ch.three hr (h1 0 (by omega)) (h1 1 (by omega)) (h1 2 (by omega)) (h2 0 (by omega)) (h2 1 (by omega)) (h3 0 le_rfl)
  | succ m ih =>
    exact (ih (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega)) fun i hi => h3 i (by omega)).extend hr (h1 _ le_rfl) (h2 _ le_rfl) (h3 _ le_rfl)

/-- The labels of the named points: `n` in the first `i` places, `c` in the place `n`, `n - 1` between. -/
def sh (n i c j : ℕ) : ℕ := if j ≤ i then n else if n ≤ j then c else n - 1

theorem sh_anti {i c : ℕ} (hc : c + 1 ≤ n) (j j' : ℕ) (h : j ≤ j') : sh n i c j' ≤ sh n i c j := by
  unfold sh
  split_ifs <;> omega

theorem sh_le {i c : ℕ} (hc : c + 1 ≤ n) (j : ℕ) : sh n i c j ≤ n := by
  unfold sh
  split_ifs <;> omega

/-- **The main theorem.** `z` is a point of `X` with the label `(n, …, n)`; then no cup `z, t₁, t₂, t₃, t₄` starts there. -/
theorem Low.no_tail (G : Low n cup K X) (hn : 3 ≤ n) (hX : #X = (2 * n).choose n) {z t1 t2 t3 t4 : P} (hz : z ∈ X)
    (hzl : ∀ a, 1 ≤ a → a ≤ n → ht cup K a z = n) (m1 : t1 ∈ K) (m2 : t2 ∈ K) (m3 : t3 ∈ K) (m4 : t4 ∈ K) (h1 : z < t1) (h2 : t1 < t2) (h3 : t2 < t3)
    (h4 : t3 < t4) (c1 : cup z t1 t2) (c2 : cup t1 t2 t3) (c3 : cup t2 t3 t4) (c4 : cup z t3 t4) : False := by
  have hr := G.bal.rule
  have mz := G.sub hz
  -- ranks of the tail
  have up : ∀ {x y w : P}, 1 ≤ R cup K true x y → w ∈ K → y < w → cup x y w → R cup K true x y + 1 ≤ R cup K true y w :=
    fun h hw hyw hc => G.bal.step (u := true) h hw hyw (by simpa [col] using hc)
  have dn : ∀ {x y w : P}, 1 ≤ R cup K false x y → w ∈ K → y < w → ¬ cup x y w → R cup K false x y + 1 ≤ R cup K false y w :=
    fun h hw hyw hc => G.bal.step (u := false) h hw hyw (by simpa [col] using hc)
  have e1 := one_le_R (cup := cup) (u := true) mz m1 h1
  have e2 := up e1 m2 h2 c1
  have e3 := up (by omega) m3 h3 c2
  have e4 := up (by omega) m4 h4 c3
  have e5 := G.bal.R_le (u := true) (x := t3) (y := t4)
  have e6 := one_le_R (cup := cup) (u := true) mz m3 (h1.trans (h2.trans h3))
  have e7 := up e6 m4 h4 c4
  have r1 : R cup K true z t1 + 2 ≤ n := by omega
  have r3 : R cup K true z t3 ≤ n := by omega
  -- the named points
  choose D hD hDl using fun i => G.exists_label hX (sh n i (n - 3)) (sh_anti (by omega)) (sh_le (by omega))
  choose F hF hFl using fun i => G.exists_label hX (sh n i (n - 1)) (sh_anti (by omega)) (sh_le (by omega))
  obtain ⟨B, hB, hBl⟩ := G.exists_label hX (sh n 0 (n - 2)) (sh_anti (by omega)) (sh_le (by omega))
  -- neighbours
  have dD : ∀ i, i + 1 < n → D i < D (i + 1) ∧ n ≤ R cup K true (D i) (D (i + 1)) := fun i hi => by
    have h := G.of_differ (a := i + 1) (hD i) (hD (i + 1)) (fun j hj hj' hne => by
      rw [hDl _ j hj hj', hDl _ j hj hj']; unfold sh; split_ifs <;> omega) (by
      rw [hDl _ _ (by omega) (by omega), hDl _ _ (by omega) (by omega)]; unfold sh; split_ifs <;> omega)
    have h' := h.2.2
    rw [hDl _ _ (by omega) (by omega)] at h'
    unfold sh at h'
    split_ifs at h' <;> first | omega | exact ⟨h.1, by omega⟩
  have dZ : D (n - 1) < z ∧ n - 2 ≤ R cup K true (D (n - 1)) z := by
    have h := G.of_differ (a := n) (hD (n - 1)) hz (fun j hj hj' hne => by
      rw [hDl _ j hj hj', hzl j hj hj']; unfold sh; split_ifs <;> omega) (by
      rw [hDl _ _ (by omega) le_rfl, hzl _ (by omega) le_rfl]; unfold sh; split_ifs <;> omega)
    have h' := h.2.2
    rw [hDl _ _ (by omega) le_rfl] at h'
    unfold sh at h'
    split_ifs at h' <;> first | omega | exact ⟨h.1, by omega⟩
  have dF : ∀ i, i < n → F i < F (i + 1) ∧ n ≤ R cup K true (F i) (F (i + 1)) := fun i hi => by
    have h := G.of_differ (a := i + 1) (hF i) (hF (i + 1)) (fun j hj hj' hne => by
      rw [hFl _ j hj hj', hFl _ j hj hj']; unfold sh; split_ifs <;> omega) (by
      rw [hFl _ _ (by omega) (by omega), hFl _ _ (by omega) (by omega)]; unfold sh; split_ifs <;> omega)
    have h' := h.2.2
    rw [hFl _ _ (by omega) (by omega)] at h'
    unfold sh at h'
    split_ifs at h' <;> first | omega | exact ⟨h.1, by omega⟩
  have hFz : F n = z := G.eq_of_ht (hF n) hz fun j hj hj' => by rw [hFl _ j hj hj', hzl j hj hj', sh, ite_eq_left hj']
  have AB := G.of_differ (a := n) (hD 0) hB (fun j hj hj' hne => by
      rw [hDl _ j hj hj', hBl j hj hj']; unfold sh; split_ifs <;> omega) (by
      rw [hDl _ _ (by omega) le_rfl, hBl _ (by omega) le_rfl]; unfold sh; split_ifs <;> omega)
  have BC := G.of_differ (a := n) hB (hF 0) (fun j hj hj' hne => by
      rw [hBl j hj hj', hFl _ j hj hj']; unfold sh; split_ifs <;> omega) (by
      rw [hBl _ (by omega) le_rfl, hFl _ _ (by omega) le_rfl]; unfold sh; split_ifs <;> omega)
  -- step 1: the cap `D 0, …, D (n-1), z, t1`
  let f : ℕ → P := fun i => if i < n then D i else if i = n then z else t1
  have S1 : Ch (neg cup) K (n - 1 + 3) (f 0) (f (n - 1 + 1)) (f (n - 1 + 2)) := by
    refine exists_ch (neg_rule hr) f (n - 1) (fun i _ => ?_) (fun i hi => ?_) fun i hi => ?_
    · simp only [f]
      split_ifs
      · exact G.sub (hD i)
      · exact mz
      · exact m1
    · simp only [f]
      split_ifs <;> first | omega | exact h1 | exact (dD i (by omega)).1 | skip
      obtain rfl : i = n - 1 := by omega
      exact dZ.1
    · simp only [f]
      split_ifs <;> first | omega | skip
      · intro hc
        have h5 := dD i (by omega)
        have h6 := up (by omega) (G.sub (hD (i + 2))) (dD (i + 1) (by omega)).1 hc
        have h7 := G.R_le (u := true) (x := D (i + 1)) (hD (i + 2))
        omega
      · obtain rfl : i = n - 2 := by omega
        rw [show n - 2 + 1 = n - 1 by omega]
        intro hc
        have h5 := dD (n - 2) (by omega)
        rw [show n - 2 + 1 = n - 1 by omega] at h5
        have h6 := up (by omega) mz dZ.1 hc
        have h7 := G.R_le (u := true) (x := D (n - 1)) hz
        omega
      · obtain rfl : i = n - 1 := by omega
        intro hc
        have h6 := up (by omega) m1 h1 hc
        omega
  have f0 : f 0 = D 0 := by simp only [f]; rw [ite_eq_left (by omega)]
  have f1 : f (n - 1 + 2) = t1 := by simp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  -- step 2: the cap `F 0, …, F (n-1), z, t3`
  let g : ℕ → P := fun i => if i ≤ n then F i else t3
  have S2 : Ch (neg cup) K (n - 1 + 3) (g 0) (g (n - 1 + 1)) (g (n - 1 + 2)) := by
    refine exists_ch (neg_rule hr) g (n - 1) (fun i _ => ?_) (fun i hi => ?_) fun i hi => ?_
    · simp only [g]
      split_ifs
      · exact G.sub (hF i)
      · exact m3
    · simp only [g]
      split_ifs <;> first | omega | exact (dF i (by omega)).1 | skip
      obtain rfl : i = n := by omega
      rw [hFz]
      exact h1.trans (h2.trans h3)
    · simp only [g]
      split_ifs <;> first | omega | skip
      · intro hc
        have h5 := dF i (by omega)
        have h6 := up (by omega) (G.sub (hF (i + 2))) (dF (i + 1) (by omega)).1 hc
        have h7 := G.R_le (u := true) (x := F (i + 1)) (hF (i + 2))
        omega
      · obtain rfl : i = n - 1 := by omega
        have h5 := dF (n - 1) (by omega)
        rw [show n - 1 + 1 = n by omega, hFz] at h5 ⊢
        intro hc
        have h6 := up (by omega) m3 (h1.trans (h2.trans h3)) hc
        omega
  have g0 : g 0 = F 0 := by simp only [g]; rw [ite_eq_left (by omega)]
  have g1 : g (n - 1 + 2) = t3 := by simp only [g]; rw [ite_eq_right (by omega)]
  rw [f0, f1] at S1
  rw [g0, g1] at S2
  -- a cup of four points with the same ends as such a cap
  have gon : ∀ {a j z' k l : P}, Ch cup K 4 a j z' → Ch (neg cup) K (n - 1 + 3) a k l → l = z' → False := by
    rintro a j z' k l C1 C2 rfl
    obtain ⟨A, hA, hc, ha, a1, a2, a3⟩ := C1.toCc
    obtain ⟨A', hA', hc', ha', b1, b2, b3⟩ := C2.toCc
    have := G.bal.gon A hA A' hA' hc hc' a l (C1.toCc.lt (by omega)) a1 a2 b1 b2 a3 b3
    omega
  have mA := G.sub (hD 0)
  have mB := G.sub hB
  have mC := G.sub (hF 0)
  -- step 3
  have s3 : cup (D 0) B (F 0) := by
    by_contra hc
    have h5 := dn (by omega) mC BC.1 hc
    omega
  have hCt : F 0 < t1 := by
    refine lt_of_le_of_lt ?_ h1
    rw [← hFz]
    have : ∀ i ≤ n, F 0 ≤ F i := fun i => by
      induction i with
      | zero => exact fun _ => le_rfl
      | succ i ih => exact fun hi => (ih (by omega)).trans (dF i (by omega)).1.le
    exact this n le_rfl
  -- step 4
  have s4 : ¬ cup B (F 0) t1 := fun hc => gon (Ch.four hr mA mB mC m1 AB.1 BC.1 hCt s3 hc) S1 rfl
  -- step 5
  have s5 : cup (F 0) t1 t2 := by
    by_contra hc
    have h5 := dn (by omega) m1 hCt s4
    have h6 := dn (by omega) m2 h2 hc
    have h7 := G.bal.R_le (u := false) (x := t1) (y := t2)
    omega
  -- step 6
  exact gon (Ch.four hr mC m1 m2 m3 hCt h2 h3 s5 c2) S2 rfl

/-! ### Corollary 1 -/

/-- `Balanced` for a part. -/
theorem Balanced.mono (G : Balanced n cup Q) (h : K ⊆ Q) : Balanced n cup K :=
  ⟨G.rule, fun A hA => G.cups A (hA.trans h), fun A hA => G.caps A (hA.trans h), fun A hA B hB => G.gon A (hA.trans h) B (hB.trans h)⟩

theorem Balanced.neg (G : Balanced n cup Q) : Balanced n (neg cup) Q where
  rule := neg_rule G.rule
  cups := fun A hA hc => G.caps A hA hc
  caps := fun A hA hc => G.cups A hA fun a ha b hb c hd h1 h2 => not_not.1 (hc a ha b hb c hd h1 h2)
  gon := fun A hA B hB hc hc' a z haz h1 h2 h3 h4 h5 h6 => by
    rw [add_comm]
    exact G.gon B hB A hA (fun a ha b hb c hd h1 h2 => not_not.1 (hc' a ha b hb c hd h1 h2)) hc a z haz h3 h4 h1 h2 h6 h5

/-- **At most `C(2n, n)` points** without a cup and a cap of `n + 2` points. -/
theorem card_le_choose (G : Balanced n cup X) (h1 : NoCup cup (n + 2) X) (h2 : NoCap cup (n + 2) X) : #X ≤ (2 * n).choose n :=
  Low.card_le (Low.of_down (K := X) G Subset.rfl (fun _ _ _ hy _ => hy) h1 h2)

/-- If all labels occur among the low points `X` and `z` is the last of them, no cup of 5 points starts at `z`. -/
theorem Low.last_no_cup (L : Low n cup K X) (hn : 3 ≤ n) (hX : #X = (2 * n).choose n) {z : P} (hz : z ∈ X) (hlast : ∀ x ∈ X, x ≤ z) {B : Finset P} (hB : B ⊆ K)
    (hc : IsCup cup B) (h5 : #B = 5) (hzB : z ∈ B) (hfirst : ∀ b ∈ B, z ≤ b) : False := by
  classical
  -- the label of `z`
  obtain ⟨w, hw, hwl⟩ := L.exists_label hX (fun _ => n) (fun _ _ _ => le_rfl) fun _ => le_rfl
  have hwz : w = z := by
    refine le_antisymm (hlast w hw) (not_lt.1 fun h => ?_)
    have h3 := L.ht_lt (L.sub hw) (L.sub hz) h
    rw [hwl _ (one_le_R (L.sub hw) (L.sub hz) h) (L.R_le hz)] at h3
    have := L.ht_le (a := R cup K false w z) hz
    omega
  subst hwz
  -- the points of the cup in order
  let e : Fin 5 ↪o P := B.orderEmbOfFin h5
  have me : ∀ i, e i ∈ B := B.orderEmbOfFin_mem h5
  have e0 : e 0 = w := by
    refine le_antisymm ?_ (hfirst _ (me 0))
    obtain ⟨i, hi⟩ : w ∈ Set.range e := by rw [B.range_orderEmbOfFin h5]; exact hzB
    rw [← hi]
    exact e.le_iff_le.2 (Fin.zero_le i)
  have lt : ∀ i j : Fin 5, i < j → e i < e j := fun i j h => e.lt_iff_lt.2 h
  have cu : ∀ i j k : Fin 5, i < j → j < k → cup (e i) (e j) (e k) := fun i j k h h' => hc _ (me i) _ (me j) _ (me k) (lt i j h) (lt j k h')
  have mk : ∀ i, e i ∈ K := fun i => hB (me i)
  exact L.no_tail hn hX hw hwl (mk 1) (mk 2) (mk 3) (mk 4) (e0 ▸ lt 0 1 (by decide)) (lt 1 2 (by decide)) (lt 2 3 (by decide)) (lt 3 4 (by decide))
    (e0 ▸ cu 0 1 2 (by decide) (by decide)) (cu 1 2 3 (by decide) (by decide)) (cu 2 3 4 (by decide) (by decide)) (e0 ▸ cu 0 3 4 (by decide) (by decide))

/-- Points of `X ∪ B` before a point of `X` lie in `X`, if `B` comes after `X`. -/
theorem mem_of_le [DecidableEq P] {B : Finset P} {z : P} (hz : z ∈ X) (hlast : ∀ x ∈ X, x ≤ z) (hfirst : ∀ b ∈ B, z ≤ b) (hx : x ∈ X) (hy : y ∈ X ∪ B) (hyx : y ≤ x) :
    y ∈ X := by
  rcases mem_union.1 hy with h | h
  · exact h
  · rwa [le_antisymm (hyx.trans (hlast x hx)) (hfirst y h)]

/-- **The last point starts no 5-cup.** -/
theorem last_no_cup (hn : 3 ≤ n) (G : Balanced n cup Q) (hXQ : X ⊆ Q) (h1 : NoCup cup (n + 2) X) (h2 : NoCap cup (n + 2) X) (hX : #X = (2 * n).choose n)
    {z : P} (hz : z ∈ X) (hlast : ∀ x ∈ X, x ≤ z) : ¬ ∃ B ⊆ Q, IsCup cup B ∧ #B = 5 ∧ z ∈ B ∧ ∀ b ∈ B, z ≤ b := by
  classical
  rintro ⟨B, hB, hc, h5, hzB, hfirst⟩
  have L : Low n cup (X ∪ B) X := Low.of_down (G.mono (union_subset hXQ hB)) subset_union_left (fun x hx y hy hyx => mem_of_le hz hlast hfirst hx hy hyx) h1 h2
  exact L.last_no_cup hn hX hz hlast subset_union_right hc h5 hzB hfirst

/-- **The last point starts no 5-cap.** For `n = 3`: 20 points without a 5-cup and a 5-cap, in a set without a 6-cup, a 6-cap and a convex heptagon. -/
theorem last_no_cap (hn : 3 ≤ n) (G : Balanced n cup Q) (hXQ : X ⊆ Q) (h1 : NoCup cup (n + 2) X) (h2 : NoCap cup (n + 2) X) (hX : #X = (2 * n).choose n)
    {z : P} (hz : z ∈ X) (hlast : ∀ x ∈ X, x ≤ z) : ¬ ∃ B ⊆ Q, IsCap cup B ∧ #B = 5 ∧ z ∈ B ∧ ∀ b ∈ B, z ≤ b :=
  last_no_cup hn G.neg hXQ h2 (fun A hA hc => h1 A hA fun a ha b hb c hd h3 h4 => not_not.1 (hc a ha b hb c hd h3 h4)) hX hz hlast

/-- The points of `X` where no chain of colour `u` with `m` points of `X` ends. -/
noncomputable def noEnd (cup : P → P → P → Prop) (u : Bool) (m : ℕ) (X : Finset P) : Finset P := by
  classical
  exact X.filter fun x => ¬ ∃ A ⊆ X, IsCup (col cup u) A ∧ #A = m ∧ x ∈ A ∧ ∀ d ∈ A, d ≤ x

/-- **Corollary 2, for cups.** `X` has no cup of `n + 2` points, and `C(2n, n)` of its points end no cap of `n + 2` points of `X`. Then the last point of `X` starts no cup of `n + 2`
points of `Q`. -/
theorem last_no_long_cup (hn : 3 ≤ n) (G : Balanced n cup Q) (hXQ : X ⊆ Q) (h1 : NoCup cup (n + 2) X) (hX : #(noEnd cup false (n + 2) X) = (2 * n).choose n)
    {z : P} (hz : z ∈ X) (hlast : ∀ x ∈ X, x ≤ z) : ¬ ∃ B ⊆ Q, IsCup cup B ∧ #B = n + 2 ∧ z ∈ B ∧ ∀ b ∈ B, z ≤ b := by
  classical
  rintro ⟨B, hB, hc, hn2, hzB, hfirst⟩
  have hsub : noEnd cup false (n + 2) X ⊆ X := by unfold noEnd; exact filter_subset _ _
  by_cases hzL : z ∈ noEnd cup false (n + 2) X
  · have L : Low n cup (X ∪ B) (noEnd cup false (n + 2) X) := by
      refine Low.of_ends (X' := X) (G.mono (union_subset hXQ hB)) (hsub.trans subset_union_left)
        (fun x hx y hy hyx => mem_of_le hz hlast hfirst (hsub hx) hy hyx) fun u x hx => ?_
      cases u
      · unfold noEnd at hx
        exact (mem_filter.1 hx).2
      · rintro ⟨A, hA, hcA, hnA, _⟩
        exact noCup_true.2 h1 A hA hcA hnA
    obtain ⟨B', hB1, hB', h5⟩ := exists_subsuperset_card_eq (s := {z}) (t := B) (n := 5) (singleton_subset_iff.2 hzB) (by simp) (by omega)
    exact L.last_no_cup hn hX hzL (fun x hx => hlast x (hsub hx)) (hB'.trans subset_union_right) (hc.mono hB') h5 (singleton_subset_iff.1 hB1)
      fun b hb => hfirst b (hB' hb)
  · -- a long cap ends at `z`: the point before `z` goes in front of the cup
    have h2 : ∃ A ⊆ X, IsCup (col cup false) A ∧ #A = n + 2 ∧ z ∈ A ∧ ∀ d ∈ A, d ≤ z := by
      by_contra h
      exact hzL (by unfold noEnd; exact mem_filter.2 ⟨hz, h⟩)
    obtain ⟨A, hA, hcA, hnA, hzA, hle⟩ := h2
    obtain ⟨p, y, hT⟩ := exists_tail (A := A) (by omega)
    obtain rfl : y = z := le_antisymm (hle y hT.2.1) (hT.le z hzA)
    obtain ⟨t, ht, ht'⟩ := exists_first (card_pos.1 (by rw [card_erase_of_mem hzB]; omega : 0 < #(B.erase y)))
    have htB := mem_of_mem_erase ht
    have hyt : y < t := lt_of_le_of_ne (hfirst t htB) (ne_of_mem_erase ht).symm
    by_cases h : cup p y t
    · have hpB : p ∉ B := fun h => absurd hT.2.2.1 (not_lt.2 (hfirst p h))
      refine G.cups (insert p B) (insert_subset (hXQ (hA hT.1)) hB)
        (hc.insert_front G.rule hzB htB hyt hT.2.2.1 (fun d hd => or_iff_not_imp_left.2 fun h => ht' d (mem_erase.2 ⟨h, hd⟩)) h) ?_
      rw [card_insert_of_notMem hpB, hn2]
    · obtain ⟨c1, n1, _⟩ := hT.extend (G.rule.col false) hcA hyt (by simpa [col] using h)
      exact noCup_col G.cups G.caps false (insert t A) (insert_subset (hB htB) (hA.trans hXQ)) c1 (by rw [n1, hnA])

/-- **Corollary 2.** For `n = 3`: `X` has no 5-cap, and 20 of its points end no 5-cup of `X`. Then the last point of `X` starts no 5-cap. -/
theorem last_no_long_cap (hn : 3 ≤ n) (G : Balanced n cup Q) (hXQ : X ⊆ Q) (h1 : NoCap cup (n + 2) X) (hX : #(noEnd cup true (n + 2) X) = (2 * n).choose n)
    {z : P} (hz : z ∈ X) (hlast : ∀ x ∈ X, x ≤ z) : ¬ ∃ B ⊆ Q, IsCap cup B ∧ #B = n + 2 ∧ z ∈ B ∧ ∀ b ∈ B, z ≤ b := by
  refine last_no_long_cup hn G.neg hXQ h1 ?_ hz hlast
  have h : col (neg cup) false = col cup true := by
    funext a b c
    simp [col, neg]
  unfold noEnd at hX ⊢
  rw [h]
  exact hX

end Heptagon.LastLow

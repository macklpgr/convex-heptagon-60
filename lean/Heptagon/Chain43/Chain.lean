module

public import Heptagon.LastLow
public import Heptagon.Own.Main

/-!
# The number of points, from statements about one side and about points without through points

The hand proof, without any formula. A *5-chain* is a cup or a cap of five points.

* `NoHead u W`: one side. A set `X` whose last point starts a 5-cup, in which no point ends both a 5-cap and a 5-cup and exactly `u` points end no 5-chain: the points that
  end no 5-cap and the points that end no 5-cup are together fewer than `W` (points in both count twice).
* `NoSplit u z`: there is no set of `u + z` points, `u` of which end no 5-chain and `z` of which start none.
* `keptBound_of_sides`: for `n ≥ 20` and any `k ≤ n - 19`, `NoHead u (max (n + 1) (u + (n + 1 - k) + 1))` for `u ≤ 20` and `NoSplit k k` give at most `n` points
  without a 6-cup, a 6-cap and a convex heptagon.
* `keptBound_42_of_sides`: the case `n = 42`, `k = 17`.
-/

@[expose] public section

open Finset

namespace Heptagon.Chain43

open FourCap Cover22 Own

variable {P : Type} [LinearOrder P]

/-- A 5-chain of `K` of colour `u` (`true`: cup, `false`: cap) ends at `x`. -/
def Ends (cup : P → P → P → Prop) (K : Finset P) (u : Bool) (x : P) : Prop :=
  ∃ A ⊆ K, IsCup (col cup u) A ∧ #A = 5 ∧ x ∈ A ∧ ∀ a ∈ A, a ≤ x

/-- A 5-chain of `K` of colour `u` starts at `x`. -/
def Starts (cup : P → P → P → Prop) (K : Finset P) (u : Bool) (x : P) : Prop :=
  ∃ A ⊆ K, IsCup (col cup u) A ∧ #A = 5 ∧ x ∈ A ∧ ∀ a ∈ A, x ≤ a

/-- No 6-cup, no 6-cap and no convex heptagon, for signs with the four-point rule. -/
structure Cls (cup : P → P → P → Prop) (K : Finset P) : Prop where
  rule : FourPointRule cup
  cups : NoCup cup 6 K
  caps : NoCap cup 6 K
  seven : NoSeven cup K

/-- The statement about one side. -/
def NoHead (u W : ℕ) : Prop :=
  ∀ (P : Type) [LinearOrder P] (cup : P → P → P → Prop) (K X : Finset P) (y : P), Cls cup K → X ⊆ K → y ∈ X → (∀ x ∈ X, x ≤ y) → Starts cup K true y →
    (∀ x ∈ X, ¬ (Ends cup X true x ∧ Ends cup X false x)) →
    ∀ C ⊆ X, ∀ A ⊆ X, (∀ x ∈ X, x ∈ C ↔ ¬ Ends cup X false x) → (∀ x ∈ X, x ∈ A ↔ ¬ Ends cup X true x) → #(C ∩ A) = u → #C + #A < W

/-- The statement about the points without through points. -/
def NoSplit (u z : ℕ) : Prop :=
  ∀ (P : Type) [LinearOrder P] (cup : P → P → P → Prop) (U Z : Finset P), Disjoint U Z → Cls cup (U ∪ Z) →
    (∀ x ∈ U, ∀ c, ¬ Ends cup (U ∪ Z) c x) → (∀ x ∈ Z, ∀ c, ¬ Starts cup (U ∪ Z) c x) → #U = u → #Z ≠ z

variable {cup : P → P → P → Prop} {K S : Finset P} {u v : Bool} {x y : P}

theorem Ends.mono (h : Ends cup S u x) (hS : S ⊆ K) : Ends cup K u x := by
  obtain ⟨A, hA, h⟩ := h
  exact ⟨A, hA.trans hS, h⟩

theorem Starts.mono (h : Starts cup S u x) (hS : S ⊆ K) : Starts cup K u x := by
  obtain ⟨A, hA, h⟩ := h
  exact ⟨A, hA.trans hS, h⟩

/-- Reading the order backwards keeps "no cup and cap with common ends and 9 points together". -/
theorem noSeven_rev {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} {K : Finset P} (h : NoSeven cup K) :
    NoSeven (P := Pᵒᵈ) (Heptagon.rev cup) K := fun A hA B hB hAc hBc a z haz haA hzA haB hzB hAl hBl =>
  h A hA B hB (isCup_rev.1 hAc) (isCap_rev.1 hBc) z a haz hzA haA hzB haB (fun v hv => (hAl v hv).symm)
    fun v hv => (hBl v hv).symm

namespace Cls

theorem mono (G : Cls cup K) (hS : S ⊆ K) : Cls cup S :=
  ⟨G.rule, noCup_mono G.cups hS, noCap_mono G.caps hS, noSeven_mono G.seven hS⟩

theorem no (G : Cls cup K) (u : Bool) : NoCup (col cup u) 6 K := LastLow.noCup_col G.cups G.caps u

theorem neg (G : Cls cup K) : Cls (FourCap.neg cup) K := by
  have h := (show Pic c43 cup K from ⟨G.rule, G.cups, G.caps, G.seven⟩).neg rfl
  exact ⟨h.rule, h.cups, h.caps, h.seven⟩

theorem rev (G : Cls cup K) : Cls (P := Pᵒᵈ) (Heptagon.rev cup) K :=
  ⟨G.rule.dual, fun A hA hc => G.cups A hA (isCup_rev.1 hc), fun A hA hc => G.caps A hA (isCap_rev.1 hc), noSeven_rev G.seven⟩

/-- **A point that ends a 5-chain and starts one does so in one colour.** -/
theorem colour (G : Cls cup K) (h1 : Ends cup K u x) (h2 : Starts cup K v x) : u = v := by
  obtain ⟨A, hA, cA, nA, xA, lA⟩ := h1
  obtain ⟨B, hB, cB, nB, xB, lB⟩ := h2
  obtain ⟨r, hr, hr'⟩ := exists_first (card_pos.1 (by rw [card_erase_of_mem xB]; omega : 0 < #(B.erase x)))
  obtain ⟨q, hq, hq'⟩ := exists_max_image (A.erase x) id (card_pos.1 (by rw [card_erase_of_mem xA]; omega))
  have rB := mem_of_mem_erase hr
  have qA := mem_of_mem_erase hq
  have xr : x < r := lt_of_le_of_ne (lB r rB) (ne_of_mem_erase hr).symm
  have qx : q < x := lt_of_le_of_ne (lA q qA) (ne_of_mem_erase hq)
  by_contra huv
  by_cases hc : col cup u q x r
  · have hrA : r ∉ A := fun h => absurd xr (not_lt.2 (lA r h))
    refine G.no u (insert r A) (insert_subset (hB rB) hA) (cA.insert_back (G.rule.col u) qA xA qx xr (fun d hd => ?_) hc) ?_
    · exact or_iff_not_imp_left.2 fun h => hq' d (mem_erase.2 ⟨h, hd⟩)
    · rw [card_insert_of_notMem hrA, nA]
  · have hc' : col cup v q x r := by
      unfold col at hc ⊢
      cases u <;> cases v <;> simp_all
    have hqB : q ∉ B := fun h => absurd qx (not_lt.2 (lB q h))
    refine G.no v (insert q B) (insert_subset (hA qA) hB) (cB.insert_front (G.rule.col v) xB rB xr qx (fun d hd => ?_) hc') ?_
    · exact or_iff_not_imp_left.2 fun h => hr' d (mem_erase.2 ⟨h, hd⟩)
    · rw [card_insert_of_notMem hqB, nB]

/-- Points that end no 5-chain are at most 20. -/
theorem card_low (G : Cls cup K) (hS : S ⊆ K) (h : ∀ x ∈ S, ∀ c, ¬ Ends cup S c x) : #S ≤ 20 := by
  have h5 : ∀ c, NoCup (col cup c) 5 S := fun c A hA hc hn => by
    obtain ⟨x, hx, hx'⟩ := exists_max_image A id (card_pos.1 (by omega))
    exact h x (hA hx) c ⟨A, hA, hc, hn, hx, hx'⟩
  have G' := G.mono hS
  exact LastLow.card_le_choose (n := 3) ⟨G'.rule, G'.cups, G'.caps, G'.seven⟩ (noCup_true.1 (h5 true)) fun A hA hc => h5 false A hA (isCap_col.2 hc)

end Cls

theorem ends_rev : Ends (P := Pᵒᵈ) (Heptagon.rev cup) K u x ↔ Starts cup K u x :=
  ⟨fun ⟨A, hA, hc, h⟩ => ⟨A, hA, (isCup_rev (cup := col cup u)).1 hc, h⟩, fun ⟨A, hA, hc, h⟩ => ⟨A, hA, (isCup_rev (cup := col cup u)).2 hc, h⟩⟩

theorem starts_rev : Starts (P := Pᵒᵈ) (Heptagon.rev cup) K u x ↔ Ends cup K u x :=
  ⟨fun ⟨A, hA, hc, h⟩ => ⟨A, hA, (isCup_rev (cup := col cup u)).1 hc, h⟩, fun ⟨A, hA, hc, h⟩ => ⟨A, hA, (isCup_rev (cup := col cup u)).2 hc, h⟩⟩

theorem ends_neg : Ends (FourCap.neg cup) K u x ↔ Ends cup K (!u) x := by unfold Ends; rw [col_neg]

theorem starts_neg : Starts (FourCap.neg cup) K u x ↔ Starts cup K (!u) x := by unfold Starts; rw [col_neg]

/-- Points that start no 5-chain are at most 20. -/
theorem Cls.card_low' (G : Cls cup K) (hS : S ⊆ K) (h : ∀ x ∈ S, ∀ c, ¬ Starts cup S c x) : #S ≤ 20 :=
  Cls.card_low (P := Pᵒᵈ) (S := S) G.rev hS fun x hx c h1 => h x hx c (ends_rev.1 h1)

/-- What the computer runs have to give, for `n` points and the cell `(k, k)`. -/
structure Sides (n k : ℕ) : Prop where
  head : ∀ u ≤ 20, NoHead u (max n (u + (n - k) + 1))
  split : NoSplit k k

open scoped Classical in
/-- Points of `K` that end no 5-chain. -/
noncomputable def low (cup : P → P → P → Prop) (K : Finset P) : Finset P := K.filter fun x => ∀ c, ¬ Ends cup K c x

open scoped Classical in
/-- Points of `K` that start no 5-chain. -/
noncomputable def low' (cup : P → P → P → Prop) (K : Finset P) : Finset P := K.filter fun x => ∀ c, ¬ Starts cup K c x

open scoped Classical in
/-- Points of `K` that end a 5-chain and start one. -/
noncomputable def thr (cup : P → P → P → Prop) (K : Finset P) : Finset P := K.filter fun x => (∃ c, Ends cup K c x) ∧ ∃ c, Starts cup K c x

open scoped Classical in
/-- One side, for a last starting point `y` that starts a 5-cup. -/
theorem side_cup {n k : ℕ} (H : Sides n k) (G : Cls cup K) (hK : #K = n) (hy : y ∈ K) (hs : Starts cup K true y) (last : ∀ x ∈ K, ∀ c, Starts cup K c x → x ≤ y)
    (hL : n ≤ 2 * #((low cup K).filter (· ≤ y)) + #(thr cup K)) : False := by
  set U' := (low cup K).filter (· ≤ y) with hU'
  set T := thr cup K with hT
  have mU : ∀ x, x ∈ U' ↔ (x ∈ K ∧ ∀ c, ¬ Ends cup K c x) ∧ x ≤ y := fun x => by simp [hU', low]
  have mT : ∀ x, x ∈ T ↔ x ∈ K ∧ (∃ c, Ends cup K c x) ∧ ∃ c, Starts cup K c x := fun x => by simp [hT, thr]
  have dUT : Disjoint U' T := disjoint_left.2 fun x h1 h2 => by
    obtain ⟨c, hc⟩ := ((mT x).1 h2).2.1
    exact ((mU x).1 h1).1.2 c hc
  have hXK : U' ∪ T ⊆ K := union_subset (fun x h => ((mU x).1 h).1.1) fun x h => ((mT x).1 h).1
  have cX : #(U' ∪ T) = #U' + #T := card_union_of_disjoint dUT
  generalize hX : U' ∪ T = X at hXK cX
  have mX : ∀ x, x ∈ X ↔ x ∈ U' ∨ x ∈ T := fun x => by rw [← hX, mem_union]
  have hyX : y ∈ X := by
    rw [mX, mU, mT]
    by_cases h : ∃ c, Ends cup K c y
    · exact .inr ⟨hy, h, _, hs⟩
    · exact .inl ⟨⟨hy, not_exists.1 h⟩, le_rfl⟩
  have hlast : ∀ x ∈ X, x ≤ y := fun x hx => by
    rcases (mX x).1 hx with h | h
    · exact ((mU x).1 h).2
    · obtain ⟨h1, _, c, h2⟩ := (mT x).1 h
      exact last x h1 c h2
  have both : ∀ x ∈ X, ¬ (Ends cup X true x ∧ Ends cup X false x) := by
    rintro x hx ⟨h1, h2⟩
    rcases (mX x).1 hx with h | h
    · exact ((mU x).1 h).1.2 _ (h1.mono hXK)
    · obtain ⟨_, _, c, h3⟩ := (mT x).1 h
      exact absurd ((G.colour (h1.mono hXK) h3).trans (G.colour (h2.mono hXK) h3).symm) (by decide)
  -- the two sets that are counted
  let C := X.filter fun x => ¬ Ends cup X false x
  let A := X.filter fun x => ¬ Ends cup X true x
  have hCA : C ∪ A = X := by
    ext x
    simp only [C, A, mem_union, mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_cases h1 : Ends cup X false x
      · exact .inr ⟨h, fun h2 => both x h ⟨h2, h1⟩⟩
      · exact .inl ⟨h, h1⟩
  have mI : ∀ x, x ∈ C ∩ A ↔ x ∈ X ∧ ∀ c, ¬ Ends cup X c x := fun x => by
    simp only [C, A, mem_inter, mem_filter, Bool.forall_bool]
    tauto
  have cI : #C + #A = #X + #(C ∩ A) := by rw [← hCA]; exact (card_union_add_card_inter C A).symm
  have hU1 : #U' ≤ #(C ∩ A) := card_le_card fun x hx => (mI x).2 ⟨(mX x).2 (.inl hx), fun c h => ((mU x).1 hx).1.2 c (h.mono hXK)⟩
  have hIX : C ∩ A ⊆ X := fun x hx => ((mI x).1 hx).1
  have hI : #(C ∩ A) ≤ 20 := G.card_low (hIX.trans hXK) fun x hx c h => ((mI x).1 hx).2 c (h.mono hIX)
  have key : ∀ W, NoHead #(C ∩ A) W → #X + #(C ∩ A) < W := fun W h => by
    have := h P cup K X y G hXK hyX hlast hs both C (filter_subset _ _) A (filter_subset _ _) (fun x hx => by simp [C, hx]) (fun x hx => by simp [A, hx]) rfl
    omega
  have hX2 : #X ≤ n - k := by
    have := key _ (H.head _ hI)
    omega
  -- the points outside `X` start no 5-chain
  have hZ : ∀ x ∈ K \ X, ∀ c, ¬ Starts cup K c x := fun x hx c h => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
    refine h2 ((mX x).2 ?_)
    by_cases h3 : ∃ c, Ends cup K c x
    · exact .inr ((mT x).2 ⟨h1, h3, c, h⟩)
    · exact .inl ((mU x).2 ⟨⟨h1, not_exists.1 h3⟩, last x h1 c h⟩)
  have h0 := card_pos.2 ⟨y, hyX⟩
  have c1 := card_sdiff_add_card_eq_card hXK
  obtain ⟨U, hU, cU⟩ := exists_subset_card_eq (s := U') (n := k) (by omega)
  obtain ⟨Z, hZ', cZ⟩ := exists_subset_card_eq (s := K \ X) (n := k) (by omega)
  have hS : U ∪ Z ⊆ K := union_subset (fun x hx => ((mU x).1 (hU hx)).1.1) fun x hx => (mem_sdiff.1 (hZ' hx)).1
  exact H.split P cup U Z (disjoint_left.2 fun x h1 h2 => (mem_sdiff.1 (hZ' h2)).2 ((mX x).2 (.inl (hU h1)))) (G.mono hS)
    (fun x hx c h => ((mU x).1 (hU hx)).1.2 c (h.mono hS)) (fun x hx c h => hZ x (hZ' hx) c (h.mono hS)) cU cZ

open scoped Classical in
/-- The same for a last starting point of any colour. -/
theorem side {n k : ℕ} (H : Sides n k) (G : Cls cup K) (hK : #K = n) (hy : y ∈ K) (hs : Starts cup K u y) (last : ∀ x ∈ K, ∀ c, Starts cup K c x → x ≤ y)
    (hL : n ≤ 2 * #((low cup K).filter (· ≤ y)) + #(thr cup K)) : False := by
  cases u
  · have e1 : low (FourCap.neg cup) K = low cup K := filter_congr fun x _ => by simp only [ends_neg, Bool.forall_bool, Bool.not_true, Bool.not_false]; tauto
    have e2 : thr (FourCap.neg cup) K = thr cup K := filter_congr fun x _ => by
      simp only [ends_neg, starts_neg, Bool.exists_bool, Bool.not_true, Bool.not_false]; tauto
    refine side_cup H G.neg hK hy (starts_neg.2 hs) (fun x hx c h => last x hx _ (starts_neg.1 h)) ?_
    rwa [e1, e2]
  · exact side_cup H G hK hy hs last hL

open scoped Classical in
/-- **No `n` points.** -/
theorem no_n {n k : ℕ} (hn : 21 ≤ n) (hk : k + 20 ≤ n) (H : Sides n k) (G : Cls cup K) (hK : #K = n) : False := by
  have mL : ∀ x, x ∈ low cup K ↔ x ∈ K ∧ ∀ c, ¬ Ends cup K c x := fun x => by simp [low]
  have mL' : ∀ x, x ∈ low' cup K ↔ x ∈ K ∧ ∀ c, ¬ Starts cup K c x := fun x => by simp [low']
  have mT : ∀ x, x ∈ thr cup K ↔ x ∈ K ∧ (∃ c, Ends cup K c x) ∧ ∃ c, Starts cup K c x := fun x => by simp [thr]
  have c1 : #(low cup K) ≤ 20 := G.card_low (S := low cup K) (filter_subset _ _) fun x hx c h => ((mL x).1 hx).2 c (h.mono (filter_subset _ _))
  have c2 : #(low' cup K) ≤ 20 := G.card_low' (S := low' cup K) (filter_subset _ _) fun x hx c h => ((mL' x).1 hx).2 c (h.mono (filter_subset _ _))
  -- the last point that starts a 5-chain, the first that ends one
  have n1 : (K.filter fun x => ∃ c, Starts cup K c x).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    have : #K ≤ #(low' cup K) := card_le_card fun x hx => (mL' x).2 ⟨hx, not_exists.1 (h hx)⟩
    omega
  have n2 : (K.filter fun x => ∃ c, Ends cup K c x).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    have : #K ≤ #(low cup K) := card_le_card fun x hx => (mL x).2 ⟨hx, not_exists.1 (h hx)⟩
    omega
  obtain ⟨y, hy, hy'⟩ := exists_max_image _ id n1
  obtain ⟨x, hx, hx'⟩ := exists_min_image _ id n2
  obtain ⟨hyK, u, hu⟩ := mem_filter.1 hy
  obtain ⟨hxK, v, hv⟩ := mem_filter.1 hx
  have last : ∀ z ∈ K, ∀ c, Starts cup K c z → z ≤ y := fun z hz c h => hy' z (mem_filter.2 ⟨hz, c, h⟩)
  have first : ∀ z ∈ K, ∀ c, Ends cup K c z → x ≤ z := fun z hz c h => hx' z (mem_filter.2 ⟨hz, c, h⟩)
  rcases lt_or_ge y x with hyx | hxy
  · -- every start of a 5-chain comes before every end of one: the points that end none and the others are the two sides
    have hS : ∀ z ∈ K \ low cup K, ∀ c, ¬ Starts cup K c z := fun z hz c hc => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
      obtain ⟨d, hd⟩ : ∃ d, Ends cup K d z := by
        by_contra h
        exact h2 ((mL z).2 ⟨h1, not_exists.1 h⟩)
      exact absurd ((first z h1 d hd).trans (last z h1 c hc)) (not_le.2 hyx)
    have hLK : low cup K ⊆ K := filter_subset _ _
    have c3 : #(K \ low cup K) ≤ 20 := (card_le_card fun z hz => (mL' z).2 ⟨(mem_sdiff.1 hz).1, hS z hz⟩).trans c2
    have c4 := card_sdiff_add_card_eq_card hLK
    obtain ⟨U, hU, cU⟩ := exists_subset_card_eq (s := low cup K) (n := k) (by omega)
    obtain ⟨Z, hZ, cZ⟩ := exists_subset_card_eq (s := K \ low cup K) (n := k) (by omega)
    have hUZ : U ∪ Z ⊆ K := union_subset (hU.trans hLK) (hZ.trans sdiff_subset)
    exact H.split P cup U Z (disjoint_left.2 fun z h1 h2 => (mem_sdiff.1 (hZ h2)).2 (hU h1)) (G.mono hUZ)
      (fun z hz c h => ((mL z).1 (hU hz)).2 c (h.mono hUZ)) (fun z hz c h => hS z (hZ hz) c (h.mono hUZ)) cU cZ
  have cover : #K ≤ #((low cup K).filter (· ≤ y)) + #((low' cup K).filter (x ≤ ·)) + #(thr cup K) := by
    refine (card_le_card (t := ((low cup K).filter (· ≤ y) ∪ (low' cup K).filter (x ≤ ·)) ∪ thr cup K) fun z hz => ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    rw [mem_union, mem_union, mem_filter, mem_filter, mL, mL', mT]
    by_cases h1 : ∃ c, Ends cup K c z
    · by_cases h2 : ∃ c, Starts cup K c z
      · exact .inr ⟨hz, h1, h2⟩
      · obtain ⟨c, hc⟩ := h1
        exact .inl (.inr ⟨⟨hz, not_exists.1 h2⟩, first z hz c hc⟩)
    · by_cases h3 : z ≤ y
      · exact .inl (.inl ⟨⟨hz, not_exists.1 h1⟩, h3⟩)
      · exact .inl (.inr ⟨⟨hz, fun c hc => h3 (last z hz c hc)⟩, hxy.trans (not_le.1 h3).le⟩)
  rcases le_or_gt n (2 * #((low cup K).filter (· ≤ y)) + #(thr cup K)) with h | h
  · exact side H G hK hyK hu last h
  -- otherwise from the other end
  have e1 : low (P := Pᵒᵈ) (Heptagon.rev cup) K = low' cup K := filter_congr fun z _ => forall_congr' fun _ => not_congr ends_rev
  have e2 : thr (P := Pᵒᵈ) (Heptagon.rev cup) K = thr cup K := filter_congr fun z _ =>
    (and_congr (exists_congr fun _ => ends_rev) (exists_congr fun _ => starts_rev)).trans and_comm
  refine side (P := Pᵒᵈ) (y := x) H G.rev hK hxK (starts_rev.2 hv) (fun z hz c hc => first z hz c (starts_rev.1 hc)) ?_
  rw [e1, e2]
  change n ≤ 2 * #((low' cup K).filter (x ≤ ·)) + #(thr cup K)
  omega

/-- **At most `n` points, from the runs for `n + 1` points and the cell `(k, k)`.** -/
theorem keptBound_of_sides {n k : ℕ} (hn : 20 ≤ n) (hk : k + 19 ≤ n) (H : Sides (n + 1) k) : KeptBound n := by
  intro P _ cup K hr h6 h6' h7
  by_contra! hK
  obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hK)
  exact no_n (by omega) (by omega) H ((show Cls cup K from ⟨hr, h6, h6', h7⟩).mono hS) hc

/-- **At most 42 points**, from the cell `(17, 17)`. -/
theorem keptBound_42_of_sides (small : ∀ u ≤ 16, NoHead u 43) (large : ∀ u, 17 ≤ u → u ≤ 20 → NoHead u (u + 27)) (split : NoSplit 17 17) : KeptBound 42 := by
  refine keptBound_of_sides (k := 17) (by norm_num) (by norm_num) ⟨fun u hu => ?_, split⟩
  rcases le_or_gt u 16 with h | h
  · rw [show max (42 + 1) (u + (42 + 1 - 17) + 1) = 43 by omega]; exact small u h
  · rw [show max (42 + 1) (u + (42 + 1 - 17) + 1) = u + 27 by omega]; exact large u h hu

end Heptagon.Chain43

module

public import Heptagon.Term.Sound

/-!
# If the pieces of `Term.base` are refuted: the statement `NoHead` about one side

`not_refuted`: a set as in `NoHead` with weight at least `p.w` gives an assignment that satisfies `base p` and the unit clauses of one piece. `noHead_of_pieces`: the four families of
pieces without a statement about the last point. `noHead_of_cases`: for a weight above 45 only the case is left in which the last point ends a 5-chain. `noHead_of_two`: both cases by
runs. The limits `Tail23`, `Tail22` and `Own.Bound25` are hypotheses.
-/

@[expose] public section

open Finset

namespace Heptagon.Term

open FourCap Cover22 Heptagon.Cnf Heptagon.Own Chain43

variable {P : Type} [LinearOrder P] {cup : P → P → P → Prop} {K X C A : Finset P} {x y : P} {u : Bool} {p : Par}

/-! ### Labels and 5-chains -/

theorem ends_iff : Chain43.Ends cup X u x ↔ ∃ w ∈ X, 4 ≤ R cup X u w x := by
  classical
  constructor
  · rintro ⟨B, hB, hc, hn, hx, hl⟩
    obtain ⟨w, z, hT⟩ := exists_tail (A := B) (by omega)
    obtain rfl : z = x := le_antisymm (hl z hT.2.1) (hT.le x hx)
    exact ⟨w, hB hT.1, le_rk ⟨B, hB, hc, hn, hT⟩⟩
  · rintro ⟨w, _, h⟩
    exact LastLow.exists_chain (b := 3) h

theorem noCupEnd_iff (G : Pic box cup X) : noCupEnd (Own.lab box cup X x) = true ↔ ¬ Chain43.Ends cup X true x := by
  rw [noCupEnd, Nat.blt_eq, G.h_lab le_rfl, ends_iff, ← not_le, not_iff_not]
  constructor
  · intro h
    obtain ⟨w, hw, _, h2⟩ := ht_spec ((show 1 ≤ 4 by omega).trans h)
    exact ⟨w, hw, h2 ▸ h⟩
  · rintro ⟨w, hw, h⟩
    have h1 := R_mem ((show 1 ≤ 4 by omega).trans h)
    exact h.trans (le_ht hw (one_le_R h1.1 h1.2.1 h1.2.2))

theorem noCapEnd_iff (G : Pic box cup X) : noCapEnd (Own.lab box cup X x) = true ↔ ¬ Chain43.Ends cup X false x := by
  rw [noCapEnd, beq_iff_eq, G.h_lab (by omega), ends_iff, ← not_iff_not, not_not]
  constructor
  · intro h
    obtain ⟨w, hw, h1, _⟩ := ht_spec (Nat.one_le_iff_ne_zero.2 h)
    exact ⟨w, hw, h1⟩
  · rintro ⟨w, hw, h⟩
    have h1 := R_mem ((show 1 ≤ 4 by omega).trans h)
    have := (one_le_R (cup := cup) (u := true) h1.1 h1.2.1 h1.2.2).trans (le_ht hw h)
    omega

/-- No point ends both: the labels are among the 50. -/
theorem lab_mem_states (G : Pic box cup X) (h : ¬ (Chain43.Ends cup X true x ∧ Chain43.Ends cup X false x)) : Own.lab box cup X x ∈ states := by
  refine List.mem_filter.2 ⟨G.lab_mem x, ?_⟩
  rw [Bool.or_eq_true, noCupEnd_iff G, noCapEnd_iff G]
  tauto

/-! ### Numbers of points and numbers of labels -/

theorem num_eq (G : Pic box cup X) (hm : ∀ x ∈ X, Own.lab box cup X x ∈ states) (f : St → Bool) :
    num box cup X true (states.filter f) = #(X.filter fun x => f (Own.lab box cup X x) = true) := by
  have e : states.filter f = box.states.filter fun s => f s && (noCupEnd s || noCapEnd s) := List.filter_filter
  have e2 : (X.filter fun x => f (Own.lab box cup X x) = true) =
      X.filter fun x => (f (Own.lab box cup X x) && (noCupEnd (Own.lab box cup X x) || noCapEnd (Own.lab box cup X x))) = true :=
    filter_congr fun x hx => by rw [(List.mem_filter.1 (hm x hx)).2, Bool.and_true]
  rw [e, e2]
  exact le_antisymm (num_le_card (by decide +kernel) _) (G.card_le_num fun s => f s && (noCupEnd s || noCapEnd s))

theorem num_twice (L : List St) :
    num box cup X true (L.flatMap fun s => (if noCupEnd s then [s] else []) ++ if noCapEnd s then [s] else []) =
      num box cup X true (L.filter noCupEnd) + num box cup X true (L.filter noCapEnd) := by
  classical
  unfold Own.num
  induction L with
  | nil => rfl
  | cons s L ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_append, List.filter_cons, List.filter_cons]
    cases noCupEnd s <;> cases noCapEnd s <;> simp only [Bool.false_eq_true, ite_true, ite_false, List.countP_cons, List.countP_nil] <;> omega

/-- What the counters need, from the numbers of points. -/
theorem nums (G : Pic box cup X) (hm : ∀ x ∈ X, Own.lab box cup X x ∈ states) (hC : C ⊆ X) (hA : A ⊆ X) (mC : ∀ x ∈ X, x ∈ C ↔ ¬ Chain43.Ends cup X false x)
    (mA : ∀ x ∈ X, x ∈ A ↔ ¬ Chain43.Ends cup X true x) (h20 : 20 ≤ #X) (lo : p.lo ≤ #(C ∩ A)) (hi : #(C ∩ A) ≤ p.hi) (hw : p.w ≤ #C + #A) (c : #C ≤ p.rc)
    (a : #A ≤ p.ra) : Nums cup X p ∧ num box cup X false lows = 20 - #(C ∩ A) := by
  have eC : num box cup X true (states.filter noCapEnd) = #C := by
    rw [num_eq G hm]
    congr 1
    ext x
    rw [mem_filter, noCapEnd_iff G]
    exact ⟨fun h => (mC x h.1).2 h.2, fun h => ⟨hC h, (mC x (hC h)).1 h⟩⟩
  have eA : num box cup X true (states.filter noCupEnd) = #A := by
    rw [num_eq G hm]
    congr 1
    ext x
    rw [mem_filter, noCupEnd_iff G]
    exact ⟨fun h => (mA x h.1).2 h.2, fun h => ⟨hA h, (mA x (hA h)).1 h⟩⟩
  have eU : num box cup X true lows = #(C ∩ A) := by
    unfold lows
    rw [num_eq G hm]
    congr 1
    ext x
    rw [mem_filter, Bool.and_eq_true, noCupEnd_iff G, noCapEnd_iff G, mem_inter]
    exact ⟨fun h => ⟨(mC x h.1).2 h.2.2, (mA x h.1).2 h.2.1⟩, fun h => ⟨hC h.1, (mA x (hC h.1)).1 h.2, (mC x (hC h.1)).1 h.1⟩⟩
  have eX : num box cup X true states = #X := by
    have := num_eq G hm fun _ => true
    rwa [List.filter_eq_self.2 fun _ _ => rfl, filter_true_of_mem fun _ _ => rfl] at this
  have eW : num box cup X true twice = #A + #C := by rw [twice, num_twice, eA, eC]
  have n1 := num_not (C := box) (cup := cup) (K := X) (L := twice)
  have n2 := num_not (C := box) (cup := cup) (K := X) (L := lows)
  have n3 := num_not (C := box) (cup := cup) (K := X) (L := states)
  have l1 : twice.length = 70 := by decide +kernel
  have l2 : lows.length = 20 := by decide +kernel
  have l3 : states.length = 50 := by decide +kernel
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega

/-! ### The situation -/

/-- A cup of five points from the last point of `X` on gives the four points `q`. -/
theorem exists_sit (G : Cls cup K) (hX : X ⊆ K) (hy : y ∈ X) (hl : ∀ x ∈ X, x ≤ y) (hs : Chain43.Starts cup K true y)
    (hb : ∀ x ∈ X, ¬ (Chain43.Ends cup X true x ∧ Chain43.Ends cup X false x)) : ∃ T pt, Sit cup T X pt := by
  classical
  obtain ⟨B, hB, hc, h5, hyB, hf⟩ := hs
  have GX : Pic box cup X := ⟨G.rule, noCup_mono G.cups hX, noCap_mono G.caps hX, noSeven_mono G.seven hX⟩
  have hT : X ∪ B ⊆ K := union_subset hX hB
  obtain ⟨pt0, h0⟩ := exists_pt GX ⟨y, hy⟩
  -- the points of the cup in order
  let e : Fin 5 ↪o P := B.orderEmbOfFin h5
  have me : ∀ i, e i ∈ B := B.orderEmbOfFin_mem h5
  have surj : ∀ w ∈ B, ∃ i, e i = w := fun w hw => by
    have : w ∈ Set.range e := by rw [B.range_orderEmbOfFin h5]; exact hw
    exact this
  have e0 : e 0 = y := by
    refine le_antisymm ?_ (hf _ (me 0))
    obtain ⟨i, hi⟩ := surj y hyB
    rw [← hi]
    exact e.le_iff_le.2 (Fin.zero_le i)
  have lt : ∀ i j : Fin 5, i < j → e i < e j := fun i j h => e.lt_iff_lt.2 h
  have cu : ∀ i j k : Fin 5, i < j → j < k → cup (e i) (e j) (e k) := fun i j k h h' => by
    simpa [col] using hc _ (me i) _ (me j) _ (me k) (lt i j h) (lt j k h')
  obtain ⟨pt, p0, p1, p2, p3, p4⟩ : ∃ pt : St → P, pt (q 0) = e 1 ∧ pt (q 1) = e 2 ∧ pt (q 2) = e 3 ∧ pt (q 3) = e 4 ∧ ∀ s, isTail s = false → pt s = pt0 s :=
    ⟨fun s => if isTail s then (if s = q 0 then e 1 else if s = q 1 then e 2 else if s = q 2 then e 3 else e 4) else pt0 s,
      by simp [isTail, tails], by simp [isTail, tails, q], by simp [isTail, tails, q], by simp [isTail, tails, q], fun s h => by simp [h]⟩
  refine ⟨X ∪ B, pt, ⟨G.rule, noCup_mono G.cups hT, noCap_mono G.caps hT, noSeven_mono G.seven hT⟩, subset_union_left, fun i hi => ?_, ?_, ?_, ?_, fun x hx => ?_,
    fun w hw => ?_, fun x hx => ?_, fun x hx => lab_mem_states GX (hb x hx), ⟨y, hy, hl, ?_⟩, ?_, ?_⟩
  · refine mem_union_right _ ?_
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact p0 ▸ me 1
    · exact p1 ▸ me 2
    · exact p2 ▸ me 3
    · exact p3 ▸ me 4
  · rw [p0, p1]; exact lt _ _ (by decide)
  · rw [p1, p2]; exact lt _ _ (by decide)
  · rw [p2, p3]; exact lt _ _ (by decide)
  · rw [p0]; exact (hl x hx).trans_lt (e0 ▸ lt 0 1 (by decide))
  · rcases mem_union.1 hw with h | h
    · exact .inl h
    · obtain ⟨i, rfl⟩ := surj w h
      by_cases hi : i = 0
      · rw [hi, e0]; exact .inl hy
      · rw [p0]; exact .inr (e.le_iff_le.2 (by omega))
  · rw [p4 _ (lab_tail x)]; exact h0 x hx
  · rw [p0, p1, ← e0]; exact cu _ _ _ (by decide) (by decide)
  · rw [p0, p1, p2]; exact cu _ _ _ (by decide) (by decide)
  · rw [p1, p2, p3]; exact cu _ _ _ (by decide) (by decide)

/-! ### The pieces -/

/-- The labels without a 5-chain that do not occur give a piece. -/
theorem exists_piece {T : Finset P} {pt : St → P} {n : ℕ} (h2 : 2 ≤ #X) (hn : num box cup X false lows = 20 - n) (lo : p.lo ≤ n) (hi : n ≤ p.hi) :
    ∃ M ∈ pieces p, AllC (val cup T X pt) (units p M) := by
  classical
  have o0 : Own.Occ box cup X box.zero := occ_zero (card_pos.1 (by omega))
  have o1 : Own.Occ box cup X box.one := occ_one h2 (by decide)
  have e : lows = box.zero :: box.one :: free := by decide +kernel
  have sorted : (order p).Pairwise fun s t => before p t s = false := by
    unfold order before
    cases p.desc <;> decide +kernel
  have perm : (order p).Perm free := by
    unfold order
    split_ifs
    · exact List.reverse_perm _
    · exact List.Perm.refl _
  have tl : ∀ s ∈ order p, isTail s = false := fun s hs => states_tail (List.mem_filter.1 (List.mem_filter.1 (perm.mem_iff.1 hs)).1).1
  obtain ⟨D, D1, D2, D3⟩ : ∃ D : List St, D.Sublist (order p) ∧ D.length = num box cup X false lows ∧ ∀ s ∈ order p, s ∈ D ↔ ¬ Own.Occ box cup X s := by
    refine ⟨(order p).filter fun s => decide (¬ Own.Occ box cup X s), List.filter_sublist, ?_, fun s hs => by simp [hs]⟩
    unfold Own.num
    rw [e, List.countP_cons_of_neg (by simp [o0]), List.countP_cons_of_neg (by simp [o1]), ← List.countP_eq_length_filter, perm.countP_eq]
    exact List.countP_congr fun s _ => by simp
  refine ⟨D.take (20 - p.hi), List.mem_sublistsLen.2 ⟨(List.take_sublist _ _).trans D1, by rw [List.length_take]; omega⟩, ?_⟩
  unfold units
  simp only [allC_append, allC_cons, allC_nil, allC_map, goodC_cons, goodC_nil, tru_occ, or_false, and_true]
  refine ⟨⟨.inr o0, .inr o1⟩, fun s hs => ?_⟩
  obtain ⟨hs, hc⟩ := List.mem_filter.1 hs
  split_ifs with h
  · have h1 : s ∈ D := List.mem_of_mem_take (List.contains_iff_mem.1 h)
    simp only [goodC_cons, goodC_nil, tru_not, tru_occ, or_false]
    exact fun h3 => (D3 s hs).1 h1 (h3.occ (tl s hs))
  · simp only [goodC_cons, goodC_nil, tru_occ, or_false]
    by_contra h3
    have h1 : s ∈ D := (D3 s hs).2 fun h4 => h3 (.inr h4)
    have h4 : s ∈ D.drop (20 - p.hi) := by
      rw [← List.take_append_drop (20 - p.hi) D, List.mem_append] at h1
      exact h1.resolve_left fun h5 => h (List.contains_iff_mem.2 h5)
    rw [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hc
    rcases hc with hc | ⟨m, hm, hc⟩
    · rw [List.drop_eq_nil_of_le (by omega)] at h4
      simp at h4
    · have h5 := sorted.sublist D1
      rw [← List.take_append_drop (20 - p.hi) D, List.pairwise_append] at h5
      exact absurd hc (by simp [h5.2.2 m hm s h4])

/-- **A set with weight at least `w` satisfies the formula and the unit clauses of one piece.** -/
theorem not_refuted (G : Cls cup K) (hX : X ⊆ K) (hy : y ∈ X) (hl : ∀ x ∈ X, x ≤ y) (hs : Chain43.Starts cup K true y)
    (hb : ∀ x ∈ X, ¬ (Chain43.Ends cup X true x ∧ Chain43.Ends cup X false x)) (hC : C ⊆ X) (hA : A ⊆ X) (mC : ∀ x ∈ X, x ∈ C ↔ ¬ Chain43.Ends cup X false x)
    (mA : ∀ x ∈ X, x ∈ A ↔ ¬ Chain43.Ends cup X true x) (lo : p.lo ≤ #(C ∩ A)) (hi : #(C ∩ A) ≤ p.hi) (h40 : p.hi + 20 ≤ p.w) (hw : p.w ≤ #C + #A) (c : #C ≤ p.rc)
    (a : #A ≤ p.ra) (low : p.last = .low → y ∈ C ∩ A) (thr : p.last = .through → y ∉ C ∩ A) : ∃ M ∈ pieces p, ¬ Unsat (base p ++ units p M) := by
  have GX : Pic box cup X := ⟨G.rule, noCup_mono G.cups hX, noCap_mono G.caps hX, noSeven_mono G.seven hX⟩
  have c1 := card_union_add_card_inter C A
  have c2 := card_le_card (union_subset hC hA)
  have c3 : #(C ∩ A) ≤ 20 := by
    have hI : C ∩ A ⊆ X := inter_subset_left.trans hC
    refine G.card_low (hI.trans hX) fun x hx c h => ?_
    obtain ⟨h1, h2⟩ := mem_inter.1 hx
    cases c
    · exact (mC x (hC h1)).1 h1 (h.mono hI)
    · exact (mA x (hA h2)).1 h2 (h.mono hI)
  have hm : ∀ x ∈ X, Own.lab box cup X x ∈ states := fun x hx => lab_mem_states GX (hb x hx)
  obtain ⟨N, n1⟩ := nums GX hm hC hA mC mA (by omega) lo hi hw c a
  have hyU : (noCupEnd (Own.lab box cup X y) && noCapEnd (Own.lab box cup X y)) = true ↔ y ∈ C ∩ A := by
    rw [Bool.and_eq_true, noCupEnd_iff GX, noCapEnd_iff GX, mem_inter, mC y hy, mA y hy, and_comm]
  have hsay : p.last.Says (Own.lab box cup X y) := by
    cases h : p.last
    · trivial
    · exact hyU.2 (low h)
    · exact Bool.eq_false_iff.2 fun h1 => thr h (hyU.1 h1)
  obtain ⟨T, pt, H⟩ := exists_sit G hX hy hl hs hb
  obtain ⟨M, hM, hU⟩ := exists_piece (T := T) (pt := pt) (p := p) (by omega) n1 lo hi
  exact ⟨M, hM, not_unsatC (allC_append.2 ⟨base_ok H (by omega) hy hl hsay N, hU⟩)⟩

/-! ### The limits -/

/-- The last point of `X` ends no 5-cap, and at most 23 points do so. -/
theorem card_noCap (t : Tail23) (G : Cls cup K) (hX : X ⊆ K) (hy : y ∈ X) (hl : ∀ x ∈ X, x ≤ y) (hs : Chain43.Starts cup K true y) (hC : C ⊆ X)
    (mC : ∀ x ∈ X, x ∈ C ↔ ¬ Chain43.Ends cup X false x) : y ∈ C ∧ #C ≤ 23 := by
  have h : y ∈ C := (mC y hy).2 fun h => absurd (G.colour (h.mono hX) hs) (by decide)
  exact ⟨h, t P cup K C y G (hC.trans hX) h (fun x hx => hl x (hC hx)) hs fun x hx h1 => (mC x (hC hx)).1 hx (h1.mono hC)⟩

/-- At most 25 points end no 5-cup. -/
theorem card_noCup (b : Bound25) (G : Cls cup K) (hX : X ⊆ K) (hA : A ⊆ X) (mA : ∀ x ∈ X, x ∈ A ↔ ¬ Chain43.Ends cup X true x) : #A ≤ 25 := by
  have h5 : NoCup cup 5 A := fun B hB hc hn => by
    obtain ⟨x, hx, hx'⟩ := exists_max_image B id (card_pos.1 (by omega))
    exact (mA x (hA (hB hx))).1 (hB hx) ⟨B, hB.trans hA, isCup_true.2 hc, hn, hx, hx'⟩
  have G' := (G.mono (hA.trans hX)).neg
  exact b P (FourCap.neg cup) A G'.rule G'.cups (fun B hB hc => h5 B hB (IsCap.neg'.1 hc)) G'.seven

/-- At most 22 points end no 5-cup, if the last point is one of them. -/
theorem card_noCup' (t : Tail22) (G : Cls cup K) (hX : X ⊆ K) (hl : ∀ x ∈ X, x ≤ y) (hs : Chain43.Starts cup K true y) (hA : A ⊆ X)
    (mA : ∀ x ∈ X, x ∈ A ↔ ¬ Chain43.Ends cup X true x) (h : y ∈ A) : #A ≤ 22 :=
  t P cup K A y G (hA.trans hX) h (fun x hx => hl x (hA hx)) hs fun x hx h1 => (mA x (hA hx)).1 hx (h1.mono hA)

/-! ### The statements -/

/-- **One side, from the pieces of one formula** without a statement about the last point. -/
theorem noHead_of_pieces {p : Par} (b : Bound25) (t : Tail23) (hl : p.last = .any) (hc : 23 ≤ p.rc) (ha : 25 ≤ p.ra) (hw : p.hi + 20 ≤ p.w)
    (h : ∀ M ∈ pieces p, Unsat (base p ++ units p M)) : ∀ u, p.lo ≤ u → u ≤ p.hi → NoHead u p.w := by
  intro u lo hi P _ cup K X y G hX hy hlast hs hb C hC A hA mC mA hu
  by_contra! h1
  obtain ⟨M, hM, h2⟩ := not_refuted G hX hy hlast hs hb hC hA mC mA (hu ▸ lo) (hu ▸ hi) hw h1 ((card_noCap t G hX hy hlast hs hC mC).2.trans hc)
    ((card_noCup b G hX hA mA).trans ha) (fun h => by simp [hl] at h) fun h => by simp [hl] at h
  exact h2 (h M hM)

/-- **One side, from two formulas**: the last point ends no 5-chain (`p`) or ends one (`p'`). -/
theorem noHead_of_two {p p' : Par} (b : Bound25) (t : Tail23) (t' : Tail22) (hl : p.last = .low) (hl' : p'.last = .through) (hc : 23 ≤ p.rc) (hc' : 23 ≤ p'.rc)
    (ha : 22 ≤ p.ra) (ha' : 25 ≤ p'.ra) (hw : p.hi + 20 ≤ p.w) (hw' : p'.hi + 20 ≤ p'.w) (e : p'.w = p.w) (h : ∀ M ∈ pieces p, Unsat (base p ++ units p M))
    (h' : ∀ M ∈ pieces p', Unsat (base p' ++ units p' M)) : ∀ u, p.lo ≤ u → u ≤ p.hi → p'.lo ≤ u → u ≤ p'.hi → NoHead u p.w := by
  intro u lo hi lo' hi' P _ cup K X y G hX hy hlast hs hb C hC A hA mC mA hu
  by_contra! h1
  obtain ⟨yC, c⟩ := card_noCap t G hX hy hlast hs hC mC
  by_cases hyA : y ∈ A
  · obtain ⟨M, hM, h2⟩ := not_refuted G hX hy hlast hs hb hC hA mC mA (hu ▸ lo) (hu ▸ hi) hw h1 (c.trans hc) ((card_noCup' t' G hX hlast hs hA mA hyA).trans ha)
      (fun _ => mem_inter.2 ⟨yC, hyA⟩) fun h => by simp [hl] at h
    exact h2 (h M hM)
  · obtain ⟨M, hM, h2⟩ := not_refuted G hX hy hlast hs hb hC hA mC mA (hu ▸ lo') (hu ▸ hi') hw' (e ▸ h1) (c.trans hc') ((card_noCup b G hX hA mA).trans ha')
      (fun h => by simp [hl'] at h) fun _ h => hyA (mem_inter.1 h).2
    exact h2 (h' M hM)

theorem unsat_append {V : Type} {F F' : List (List (Lit V))} (h : Unsat F) : Unsat (F ++ F') :=
  fun ⟨v, hv⟩ => h ⟨v, fun c hc => hv c (List.mem_append_left _ hc)⟩

/-- **One side with a weight above 45, from one formula**: the last point ends a 5-chain. Otherwise the weight is at most 23 + 22. -/
theorem noHead_of_cases {p : Par} (b : Bound25) (t : Tail23) (t' : Tail22) (hl : p.last = .through) (hc : 23 ≤ p.rc) (ha : 25 ≤ p.ra) (hw : 45 < p.w) (h20 : p.hi + 20 ≤ p.w)
    (hP : Unsat (base p)) : ∀ u, p.lo ≤ u → u ≤ p.hi → NoHead u p.w := by
  intro u lo hi P _ cup K X y G hX hy hlast hs hb C hC A hA mC mA hu
  by_contra! h1
  obtain ⟨yC, c⟩ := card_noCap t G hX hy hlast hs hC mC
  by_cases hyA : y ∈ A
  · have := card_noCup' t' G hX hlast hs hA mA hyA
    omega
  · obtain ⟨M, _, h2⟩ := not_refuted G hX hy hlast hs hb hC hA mC mA (hu ▸ lo) (hu ▸ hi) h20 h1 (c.trans hc) ((card_noCup b G hX hA mA).trans ha)
      (fun h => by simp [hl] at h) fun _ h => hyA (mem_inter.1 h).2
    exact h2 (unsat_append hP)

/-! ### The runs -/

/-- **One side, from the pieces of one formula**, in either order of naming. -/
theorem Refuted.noHead {p : Par} (r : Refuted p) (b : Bound25) (t : Tail23) {u : ℕ} (lo : p.lo ≤ u) (hi : u ≤ p.hi) (hl : p.last = .any := by rfl)
    (hc : 23 ≤ p.rc := by decide) (ha : 25 ≤ p.ra := by decide) (hw : p.hi + 20 ≤ p.w := by decide) : NoHead u p.w := by
  obtain ⟨d, h⟩ := r
  exact noHead_of_pieces (p := { p with desc := d }) b t hl hc ha hw h u lo hi

theorem noHead_20 (b : Bound25) (t : Tail23) (t' : Tail22) (h : Unsat (base p47_20_YP)) : NoHead 20 47 :=
  noHead_of_cases b t t' rfl le_rfl le_rfl (by decide) (by decide) h 20 le_rfl le_rfl

end Heptagon.Term

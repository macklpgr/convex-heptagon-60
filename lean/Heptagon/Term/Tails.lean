module

public import Heptagon.Term.Limits
public import Heptagon.Signed44.Abstract

/-!
# The two limits from the published formulas

`tail23` (T24 of A. Uyar) and `tail22` (Lemma 4.1 of C. Rey Gonzalez): the formulas are the hypotheses. The points of `K` are moved into the real numbers, as in
`kept44_abstract`.
-/

@[expose] public section

open Finset

namespace Heptagon.Term

open Chain43 FourCap

variable {P : Type} [LinearOrder P] {cup : P → P → P → Prop} {K X : Finset P} {x y : P} {c : Bool}

theorem isCup_col {A : Finset P} : IsCup (col cup true) A ↔ IsCup cup A := by simp [IsCup, col]

theorem chain_of_col (hr : FourPointRule cup) {A : Finset P} (hA : A ⊆ K) (h : IsCup (col cup c) A) :
    (⟨⟩ : ES7A.Frame (Signed44.pattern cup K hr)).chain c (A.image (Signed44.place K)) := by
  cases c
  · refine ES7A.Frame.chain_false.2 fun a' ha' b' hb' c' hc' ab bc n => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.1 ha'
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hb'
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hc'
    exact isCap_col.1 h a ha b hb c hc (Signed44.lt_of_place (hA hb) ab) (Signed44.lt_of_place (hA hc) bc) ((Signed44.sign_iff cup (hA ha) (hA hb) (hA hc)).1 n)
  · refine ES7A.Frame.chain_true.2 fun a' ha' b' hb' c' hc' ab bc => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.1 ha'
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hb'
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hc'
    exact (Signed44.sign_iff cup (hA ha) (hA hb) (hA hc)).2 (isCup_col.1 h a ha b hb c hc (Signed44.lt_of_place (hA hb) ab) (Signed44.lt_of_place (hA hc) bc))

theorem col_of_chain (hr : FourPointRule cup) {A : Finset P} (hA : A ⊆ K)
    (h : (⟨⟩ : ES7A.Frame (Signed44.pattern cup K hr)).chain c (A.image (Signed44.place K))) : IsCup (col cup c) A := by
  cases c
  · exact isCap_col.2 (Signed44.isCap_of_sign hA (ES7A.Frame.chain_false.1 h))
  · exact isCup_col.2 (Signed44.isCup_of_sign hA (ES7A.Frame.chain_true.1 h))

theorem ends_of_place (hr : FourPointRule cup) (hX : X ⊆ K) (hx : x ∈ X)
    (h : (⟨⟩ : ES7A.Frame (Signed44.pattern cup K hr)).Ends c (X.image (Signed44.place K)) 5 (Signed44.place K x)) : Chain43.Ends cup X c x := by
  obtain ⟨T, hT, hn, hc, hxT, hle⟩ := h
  obtain ⟨A, hA, rfl⟩ := subset_image_iff.1 hT
  have hA : A ⊆ X := hA
  have hAK := hA.trans hX
  refine ⟨A, hA, col_of_chain hr hAK hc, ?_, ?_, fun a ha => Signed44.le_of_place (hAK ha) (hX hx) (hle _ (mem_image_of_mem _ ha))⟩
  · rwa [card_image_of_injOn fun a ha b hb => Signed44.place_inj (hAK ha) (hAK hb)] at hn
  · obtain ⟨a, ha, e⟩ := mem_image.1 hxT
    rwa [← Signed44.place_inj (hAK ha) (hX hx) e]

theorem starts_place (hr : FourPointRule cup) (h : Chain43.Starts cup K c y) :
    (⟨⟩ : ES7A.Frame (Signed44.pattern cup K hr)).Starts c (K.image (Signed44.place K)) 5 (Signed44.place K y) := by
  obtain ⟨A, hA, hc, hn, hy, hle⟩ := h
  refine ⟨A.image (Signed44.place K), image_subset_image hA, ?_, chain_of_col hr hA hc, mem_image_of_mem _ hy, fun b hb => ?_⟩
  · rwa [card_image_of_injOn fun a ha b hb => Signed44.place_inj (hA ha) (hA hb)]
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
    rcases (hle a ha).eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Signed44.place_lt (hA hy) h).le

/-- **At most 23 points without a 5-cap, if the last one starts a 5-cup.** -/
theorem tail23 (t24 : ES7A.T24Unsat) : Tail23 := by
  intro P _ cup K X y G hX hy last st no
  have h := ES7A.Published.terminal_of_formulas t24 (⟨⟩ : ES7A.Frame (Signed44.pattern cup K G.rule)) trivial (Signed44.avoid G.rule G.caps G.seven)
    (Signed44.balanced G.rule G.cups G.caps) false (X.image (Signed44.place K)) (image_subset_image hX) (Signed44.place K y) (mem_image_of_mem _ hy)
    (fun v hv => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      rcases (last x hx).eq_or_lt with rfl | h
      · exact le_rfl
      · exact (Signed44.place_lt (hX hx) h).le)
    (fun v hv he => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      exact no x hx (ends_of_place G.rule hX hx he))
    (starts_place G.rule st)
  rwa [card_image_of_injOn fun a ha b hb => Signed44.place_inj (hX ha) (hX hb)] at h

/-- **At most 22 points without a 5-cup, if the last one starts a 5-cup.** -/
theorem tail22 (s23 : ES7A.Same23Unsat) : Tail22 := by
  intro P _ cup K X y G hX hy last st no
  have h := ES7A.Published.same_of_formulas s23 (⟨⟩ : ES7A.Frame (Signed44.pattern cup K G.rule)) trivial (Signed44.avoid G.rule G.caps G.seven)
    (Signed44.balanced G.rule G.cups G.caps) true (X.image (Signed44.place K)) (image_subset_image hX) (Signed44.place K y) (mem_image_of_mem _ hy)
    (fun v hv => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      rcases (last x hx).eq_or_lt with rfl | h
      · exact le_rfl
      · exact (Signed44.place_lt (hX hx) h).le)
    (fun v hv he => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      exact no x hx (ends_of_place G.rule hX hx he))
    (starts_place G.rule st)
  rwa [card_image_of_injOn fun a ha b hb => Signed44.place_inj (hX ha) (hX hb)] at h

end Heptagon.Term

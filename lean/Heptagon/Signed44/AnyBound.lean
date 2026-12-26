module

public import Heptagon.Signed44.Abstract
public import Heptagon.Cover21.Final

/-!
# The statement `KeptBound M`: at most `M` points, for abstract signs

`KeptBound M`: a finite set with signs that satisfy the four-point rule, without 6-cup, without 6-cap, and without a cup and a cap
with common ends and 9 points together, has at most `M` points. No points of the plane occur. `keptBound_44`: the 62 formulas give
`KeptBound 44`.
-/

@[expose] public section

open Finset

namespace Heptagon

/-- At most `M` points, for abstract signs. -/
def KeptBound (M : ℕ) : Prop :=
  ∀ (P : Type) [LinearOrder P] (cup : P → P → P → Prop) (K : Finset P),
    FourPointRule cup → NoCup cup 6 K → NoCap cup 6 K → NoSeven cup K → #K ≤ M

theorem keptBound_44 (hk : ∀ x ∈ kept, x.IsUnsat) : KeptBound 44 := fun _ _ _ _ hr h6 h6' h7 => kept44_abstract hr h6 h6' h7 hk

/-- It is enough to exclude `M + 1` points in the order `0 < 1 < … < M`. -/
theorem keptBound_of_fin {M : ℕ} (h : ∀ cup : Fin (M + 1) → Fin (M + 1) → Fin (M + 1) → Prop,
    FourPointRule cup → NoCup cup 6 univ → NoCap cup 6 univ → NoSeven cup univ → False) : KeptBound M := by
  intro P _ cup K hr h6 h6' h7
  by_contra! hM
  obtain ⟨K', hK, hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hM)
  let e : Fin (M + 1) ↪o P := K'.orderEmbOfFin hc
  have he : ∀ A : Finset (Fin (M + 1)), A.map e.toEmbedding ⊆ K := fun A x hx => by
    obtain ⟨i, _, rfl⟩ := mem_map.1 hx
    exact hK (K'.orderEmbOfFin_mem hc i)
  have hcup : ∀ {A : Finset (Fin (M + 1))}, IsCup (fun a b c => cup (e a) (e b) (e c)) A → IsCup cup (A.map e.toEmbedding) := by
    intro A hA x hx y hy z hz xy yz
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hy
    obtain ⟨k, hk, rfl⟩ := mem_map.1 hz
    exact hA i hi j hj k hk (e.lt_iff_lt.1 xy) (e.lt_iff_lt.1 yz)
  have hcap : ∀ {A : Finset (Fin (M + 1))}, IsCap (fun a b c => cup (e a) (e b) (e c)) A → IsCap cup (A.map e.toEmbedding) := by
    intro A hA x hx y hy z hz xy yz
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hy
    obtain ⟨k, hk, rfl⟩ := mem_map.1 hz
    exact hA i hi j hj k hk (e.lt_iff_lt.1 xy) (e.lt_iff_lt.1 yz)
  refine h (fun a b c => cup (e a) (e b) (e c))
    (fun a b c d ab bc cd => hr _ _ _ _ (e.lt_iff_lt.2 ab) (e.lt_iff_lt.2 bc) (e.lt_iff_lt.2 cd))
    (fun A _ hA hs => h6 _ (he A) (hcup hA) ((card_map _).trans hs)) (fun A _ hA hs => h6' _ (he A) (hcap hA) ((card_map _).trans hs)) ?_
  intro A _ B _ hA hB a z haz haA hzA haB hzB hAl hBl
  have := h7 _ (he A) _ (he B) (hcup hA) (hcap hB) (e a) (e z) (e.lt_iff_lt.2 haz)
    (mem_map_of_mem _ haA) (mem_map_of_mem _ hzA) (mem_map_of_mem _ haB) (mem_map_of_mem _ hzB)
    (fun v hv => by
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hv
      exact ⟨e.le_iff_le.2 (hAl i hi).1, e.le_iff_le.2 (hAl i hi).2⟩)
    (fun v hv => by
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hv
      exact ⟨e.le_iff_le.2 (hBl i hi).1, e.le_iff_le.2 (hBl i hi).2⟩)
  rwa [card_map, card_map] at this

end Heptagon

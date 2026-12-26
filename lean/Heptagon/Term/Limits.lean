module

public import Heptagon.Chain43.Chain

/-!
# Two limits for sets whose last point starts a 5-cup

`Tail23`: such a set without a 5-cap has at most 23 points. `Tail22`: such a set without a 5-cup has at most 22 points. Only the statements; the soundness
of the formula `Term.base` uses them as hypotheses.
-/

@[expose] public section

open Finset

namespace Heptagon.Term

open Chain43

/-- At most 23 points, if the last one starts a 5-cup and no 5-cap ends in the set. -/
def Tail23 : Prop :=
  ∀ (P : Type) [LinearOrder P] (cup : P → P → P → Prop) (K X : Finset P) (y : P), Cls cup K → X ⊆ K → y ∈ X → (∀ x ∈ X, x ≤ y) → Chain43.Starts cup K true y →
    (∀ x ∈ X, ¬ Chain43.Ends cup X false x) → #X ≤ 23

/-- At most 22 points, if the last one starts a 5-cup and no 5-cup ends in the set. -/
def Tail22 : Prop :=
  ∀ (P : Type) [LinearOrder P] (cup : P → P → P → Prop) (K X : Finset P) (y : P), Cls cup K → X ⊆ K → y ∈ X → (∀ x ∈ X, x ≤ y) → Chain43.Starts cup K true y →
    (∀ x ∈ X, ¬ Chain43.Ends cup X true x) → #X ≤ 22

end Heptagon.Term

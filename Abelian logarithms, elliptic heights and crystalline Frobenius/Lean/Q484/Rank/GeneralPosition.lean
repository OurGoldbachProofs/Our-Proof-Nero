import Q484.Rank.ProjectedIntegral
import Q484.Rank.ProjectedZero

namespace Q484.Rank
open Module Q484.Geometry
open scoped CategoryTheory.MonObj

def generalPosition (p : ℕ) [Fact p.Prime] (A : AbelianVariety ℚ)
    {ρ : Type} [Fintype ρ] (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p])) : Prop :=
  ∀ (Γ : AddSubgroup A.points) (n : ℕ) (q : Matrix (Fin n) ρ ℚ),
    Function.Surjective (rationalProjection ℚ q) →
    finrank ℚ_[p] (Submodule.span ℚ_[p] (Set.range fun x : Γ =>
      rationalProjection ℚ_[p] q (log (A.extend ℚ_[p] x.val)))) = min n (finrank ℤ Γ)

end Q484.Rank

import Q484.Geometry.Statement

namespace Q484.Rank
open Q484.Geometry

variable {K : Type} [Field K] (A : AbelianVariety K) {ρ : Type} [Fintype ρ]

/-- The parameter differentials identify the tangent space with its coordinates. -/
noncomputable def lieParameterEquiv (D : A.parameters ρ) (hD : A.goodParameters D) :
    lieSpace A.variety A.origin ≃ₗ[K] (ρ → K) :=
  LinearEquiv.ofBijective
    (LinearMap.pi (fun i => (LinearMap.proj (D.germ i)).comp (Lie.eval A.variety A.origin)))
    hD.2

theorem card_eq_lie_finrank (D : A.parameters ρ) (hD : A.goodParameters D) :
    Fintype.card ρ = Module.finrank K (lieSpace A.variety A.origin) := by
  rw [(lieParameterEquiv A D hD).finrank_eq, Module.finrank_pi]

end Q484.Rank

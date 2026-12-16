import Q484.Curve.SchemeParameter
import Q484.Curve.TranscendentalDerivation

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Filter Topology
attribute [local instance] sectionAlgebra
variable {F L : Type} [Field F] [CharZero F] [NontriviallyNormedField L]
    [Algebra F L] [CharZero L] [CompleteSpace L]

/-- At a transcendental point of an integral curve, a regular section
with transcendental value can itself be used as a local parameter.
All regular functions on the chosen affine open are analytic along the arc. -/
theorem transcendental_scheme_parameter
    {X : Over (Spec (.of F))} [LocallyOfFiniteType X.hom]
    (U : X.left.Opens) (hu : IsAffineOpen U) [IsDomain Γ(X.left, U)]
    (hr : Algebra.trdeg F Γ(X.left, U) ≤ 1)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (ultra : ∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : Over.mk (fieldSpecMap F L) ⟶ X) (hx : x.left (⊥ : PrimeSpectrum L) ∈ U)
    (t : Γ(X.left, U)) (ht : Transcendental F (sectionValue U t x.left hx)) :
    ∃ (y : L → (Over.mk (fieldSpecMap F L) ⟶ X))
      (hy : ∀ z, (y z).left (⊥ : PrimeSpectrum L) ∈ U), y 0 = x ∧
      (∀ a, AnalyticAt L (fun z => sectionValue U a (y z).left (hy z)) 0) ∧
      (fun z => sectionValue U t (y z).left (hy z)) =ᶠ[𝓝 0]
        fun z => sectionValue U t (y 0).left (hy 0) + z := by
  let _ := curve_section_finite U hu
  have ht' : Transcendental F t := fun h => ht (h.algHom (ambientEval U x hx))
  obtain ⟨D,hD⟩ := transcendental_derivation ht'
  have hi := affine_transcendental_injective (ambientEval U x hx) hr t ht
  obtain ⟨y,hy,h0,ha,he⟩ := parameter_of_regular_derivation U hu p ultra x hx D t
    ((map_ne_zero_iff _ hi).mpr hD)
  subst x
  exact ⟨y,hy,rfl,ha,he⟩

end Q484.Curve

import Q484.Curve.AffineLocalOrder
import Q484.Curve.TranscendentalDerivation

namespace Q484.Curve
open Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] sectionAlgebra
variable {F K L : Type} [Field F] [CharZero F] [IsAlgClosed F] [Field K]
    [NontriviallyNormedField L] [Algebra F K] [Algebra F L]

set_option maxHeartbeats 1200000 in
theorem curve_separating (X : Over (Spec (.of F))) (U : X.left.Opens)
    [IsDomain Γ(X.left, U)] [Algebra Γ(X.left, U) K] [IsFractionRing Γ(X.left, U) K]
    [IsScalarTower F Γ(X.left, U) K]
    (x : L → (Over.mk (fieldSpecMap F L) ⟶ X))
    (hx : ∀ z, (x z).left (⊥ : PrimeSpectrum L) ∈ U)
    (S : Finset Γ(X.left, U)) (hs : Algebra.adjoin F (S : Set Γ(X.left, U)) = ⊤)
    (t : Γ(X.left, U))
    (ht : (fun z => sectionValue U t (x z).left (hx z)) =ᶠ[𝓝 0]
      fun z => sectionValue U t (x 0).left (hx 0) + z) :
    Transcendental F (algebraMap Γ(X.left, U) K t) ∧
      ∃ δ : Derivation F K K, δ (algebraMap Γ(X.left, U) K t) = 1 := by
  letI : Algebra.FiniteType F Γ(X.left, U) := ⟨⟨S,hs⟩⟩
  letI : Algebra.EssFiniteType Γ(X.left, U) K := .of_isLocalization _ (nonZeroDivisors Γ(X.left, U))
  letI : Algebra.EssFiniteType F K := .comp F Γ(X.left, U) K
  suffices h : Transcendental F (algebraMap Γ(X.left, U) K t) from
    ⟨h,transcendental_field_derivation h⟩
  intro h
  have surj : Function.Bijective (algebraMap F (algebraicClosure F K)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  obtain ⟨b,hb⟩ := surj.2 ⟨_,mem_algebraicClosure_iff.mpr h⟩
  have e : algebraMap F K b = algebraMap Γ(X.left, U) K t :=
    congrArg (fun w : algebraicClosure F K => (w : K)) hb
  rw [IsScalarTower.algebraMap_apply F Γ(X.left, U) K] at e
  have he := IsFractionRing.injective Γ(X.left, U) K e
  have ev (z : L) : sectionValue U t (x z).left (hx z) = algebraMap F L b := by
    rw [← he]
    exact (ambientEval U (x z) (hx z)).commutes b
  have hd : HasDerivAt (fun z => sectionValue U t (x z).left (hx z)) 1 0 :=
    ((hasDerivAt_id' (0 : L)).const_add (sectionValue U t (x 0).left (hx 0))).congr_of_eventuallyEq ht
  have hc : HasDerivAt (fun z => sectionValue U t (x z).left (hx z)) 0 0 :=
    (hasDerivAt_const (0 : L) (algebraMap F L b)).congr_of_eventuallyEq (Eventually.of_forall ev)
  exact one_ne_zero (hd.unique hc)

end Q484.Curve

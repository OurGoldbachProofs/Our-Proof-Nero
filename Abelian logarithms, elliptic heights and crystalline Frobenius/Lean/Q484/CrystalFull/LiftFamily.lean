import Q484.CrystalFull.LiftReduction
import Q484.CrystalFull.LiftSpecified

namespace Q484.CrystalFull

/-- Assemble integral graphs over a single number field, retaining the
specified endomorphisms, and deduce nonscalarity in characteristic zero.
The hypotheses on the reduction map concern points alone. -/
theorem common_field_and_nonscalar {K k I : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [Finite I] [Field k] [DecidableEq K] [DecidableEq k]
    (R : Subring K) (red : R →+* k) (locality : ∀ t, red t ≠ 0 → IsUnit t)
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (E : I → WeierstrassCurve K) [∀ i, (E i).toAffine.IsElliptic]
    (D : I → WeierstrassCurve k) [∀ i, (D i).toAffine.IsElliptic]
    [∀ i, Infinite (D i).toAffine.Point]
    (a : ∀ i, AddMonoid.End (E i).toAffine.Point)
    (b : ∀ i, AddMonoid.End (D i).toAffine.Point)
    (ns : ∀ i (n : ℤ), ∃ y, b i y ≠ n • y)
    (r : ∀ i, (E i).toAffine.Point →+ (D i).toAffine.Point)
    (surj : ∀ i, Function.Surjective (r i))
    (chart : ∀ i, affineReduction R.subtype red (E i).toAffine (D i).toAffine (r i))
    (graphs : ∀ i, ∃ (W : WeierstrassCurve R) (T : Bool × Bool → MvPolynomial Bool R),
      W.IsElliptic ∧ W.map R.subtype = E i ∧ W.map red = D i ∧
      represents (E i) (MvPolynomial.map R.subtype ∘ T) (a i) ∧
      represents (D i) (MvPolynomial.map red ∘ T) (b i)) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
      ∀ i, (∀ z, r i (a i z) = b i (r i z)) ∧ (∀ n : ℤ, ∃ x, a i x ≠ n • x) ∧
      ∃ (V : WeierstrassCurve (integralPart R F))
        (U : Bool × Bool → MvPolynomial Bool (integralPart R F)),
        V.IsElliptic ∧ V.map (R.subtype.comp (integralPart R F).subtype) = E i ∧
        V.map (red.comp (integralPart R F).subtype) = D i ∧
        represents (E i) (MvPolynomial.map (R.subtype.comp (integralPart R F).subtype) ∘ U) (a i) ∧
        represents (D i) (MvPolynomial.map (red.comp (integralPart R F).subtype) ∘ U) (b i) := by
  choose W T good generic special ga gb using graphs
  letI : ∀ i, (W i).IsElliptic := good
  obtain ⟨F,hF,hL,h⟩ := descend_specified_graphs R red L E D a b W T generic special ga gb
  refine ⟨F,hF,hL,fun i => ?_⟩
  have comm := reduction_from_graphs R.subtype Subtype.val_injective red locality
    (E i) (D i) (r i) (surj i) (chart i) (a i) (b i) (T i) (ga i) (gb i)
  exact ⟨comm,nonscalar_of_reduction (r i) (surj i) (a i) (b i) comm (ns i),h i⟩

end Q484.CrystalFull

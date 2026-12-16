import Q484.Projection.ShiftData
import Q484.Projection.ShiftRecover

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddChange MvPolynomial
namespace Q484.Projection
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {I T K : Type} [Field K] (A : AbelianVariety K)
  (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
  (he : e ≫ projection I K = A.variety.hom) (l : T → I)

private theorem shiftPivotRel (i : I) {F : Type} [Field F] [Algebra K F]
    (y : A.pointsOver F) (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i) :
    ShiftRel (A := A) e i (pivotRatios e i y hy) := by
  have h : (ambientEval _ y.toMul hy).comp (aeval (shiftGen (A := A) e i)) =
      aeval (R := K) (pivotRatios e i y hy) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rfl
  intro q hq
  rw [← h, AlgHom.comp_apply, hq, map_zero]

include he in
theorem exists_shiftUniversal : Nonempty (ShiftUniversal A e l) := by
  let J : Ideal (MvPolynomial (T × I) K) := Ideal.span
    {p | ∃ (r : T) (q : MvPolynomial I K),
      aeval (shiftGen (A := A) e (l r)) q = 0 ∧ p = rename (Prod.mk r) q}
  let p := fun (r : T) (j : I) => Ideal.Quotient.mk J (X (r,j))
  have hp (r : T) : ShiftRel (A := A) e (l r) (p r) := by
    have h : aeval (R := K) (p r) = (Ideal.Quotient.mkₐ K J).comp (rename (Prod.mk r)) := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [aeval_X, AlgHom.comp_apply, rename_X]
      rfl
    intro q hq
    rw [h, AlgHom.comp_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨r, q, hq, rfl⟩)
  let u : T → (Over.mk (chartBase K (MvPolynomial (T × I) K ⧸ J)) ⟶ A.variety) :=
    fun r => Over.homMk (shiftChart e he (l r) (p r) (hp r))
      (shiftChart_over e he (l r) (p r) (hp r))
  refine ⟨⟨J, u, ?_, ?_⟩⟩
  · intro F _ _ t ht z
    have h : J ≤ RingHom.ker (aeval (R := K) z).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨r, q, hq, rfl⟩
      change aeval z (rename (Prod.mk r) q) = 0
      rw [aeval_rename]
      exact shiftPivotRel A e (l r) (t r) (ht r) q hq
    let φ := Ideal.Quotient.liftₐ J (aeval (R := K) z) (fun _ hm => h hm)
    refine ⟨φ, fun _ => rfl, fun r => ?_⟩
    apply Over.OverMorphism.ext
    exact shiftChart_eval e he (l r) (p r) (hp r) φ (t r) (ht r)
      (fun j => aeval_X (R := K) z (r,j))
  · intro F _ _ φ r y
    exact shiftChart_recover e he (l r) (p r) (hp r) φ y rfl

end Q484.Projection

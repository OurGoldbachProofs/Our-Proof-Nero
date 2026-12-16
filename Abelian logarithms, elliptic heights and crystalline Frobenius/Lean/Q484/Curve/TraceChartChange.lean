import Q484.Geometry.LogSame
import Q484.Spread.ChartGood
import Q484.Geometry.Trivial

namespace Q484.Curve
open Q484.Geometry Q484.Spread CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

private theorem change_bijective {F k : Type} [Field F] [Field k] [Algebra F k]
    (e : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F)) :
    Function.Bijective (Matrix.toLin' ((LinearMap.toMatrix' e.toLinearMap).map
      (algebraMap F k))) := by
  have hinv : LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' e.toLinearMap = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun v => e.symm_apply_apply v
  have hm := congrArg (algebraMap F k).mapMatrix hinv
  rw [map_mul, map_one] at hm
  have he := congrArg Matrix.toLin' hm
  rw [Matrix.toLin'_mul, Matrix.toLin'_one] at he
  have hi : Function.Injective (Matrix.toLin' ((LinearMap.toMatrix' e.toLinearMap).map
      (algebraMap F k))) := by
    apply Function.LeftInverse.injective (g := Matrix.toLin'
      ((LinearMap.toMatrix' e.symm.toLinearMap).map (algebraMap F k)))
    exact fun v => DFunLike.congr_fun he v
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra.IsAlgebraic ℚ Ω]

theorem traceChartChange (A : AbelianVariety Ω) (C D : A.parameters (Fin 4))
    (hc : A.goodParameters C) (hd : A.goodParameters D)
    (p : ℕ) [Fact p.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
    [CompleteSpace k] [NormedAlgebra ℚ_[p] k] [Algebra Ω k]
    (f g : A.points →+ (Fin 4 → k)) (hf : A.normalizedLog p C f)
    (hg : A.normalizedLog p D g) :
    ∃ T : (Fin 4 → k) ≃ₗ[k] (Fin 4 → k), ∀ x, T (f x) = g x := by
  let E := A.trivialExtension
  have hc' := A.trivial_goodParameters C hc
  have hd' := A.trivial_goodParameters D hd
  let u := LinearEquiv.ofBijective (chartDerivative C) hc.2
  let v := LinearEquiv.ofBijective (chartDerivative D) hd.2
  have hm : E.coordinateMatrix C hc' D = LinearMap.toMatrix' (u.symm.trans v).toLinearMap := by
    ext i j
    have hj : E.coordinateVector C hc' j = u.symm (Pi.single j 1) := by
      apply u.injective
      rw [u.apply_symm_apply]
      exact E.coordinateVector_spec C hc' j
    unfold VectorExtension.coordinateMatrix
    rw [hj]
    rfl
  have hz : E.ambientCoord D (0 : E.ambientPoints k) = 0 := by
    rw [← map_zero (restrictPoints E.total (fieldPointArrow Ω k)), E.ambientCoord_extend]
    funext i
    rw [VectorExtension.parameterValues, dite_eq_left D.he]
    exact (congrArg (algebraMap Ω k) (hd'.1 i)).trans (map_zero _)
  refine ⟨LinearEquiv.ofBijective _ (change_bijective (k := k) (u.symm.trans v)), fun x => ?_⟩
  have h := E.normalizedLog_change C hc' D p hz f hf g hg x
  rw [hm] at h
  exact h.symm

end
end Q484.Curve

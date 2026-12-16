import Q484.Projection.ProjectiveChartOverlap

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
namespace Q484.Projection.ProjectiveChart
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {ι : Type} (K : Type) [Field K] (i j : ι)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem ratio_diag : ratio K i i = 1 := by
  apply (ext_iff_val _ _).mpr
  change forgetDegree K i (ratio K i i) = forgetDegree K i 1
  have hu : IsUnit (inc K i (X i)) := IsLocalization.Away.algebraMap_isUnit _
  apply hu.mul_right_cancel
  rw [map_one, one_mul]
  exact (clear_ratio K i i).symm

def ratioRes (a b : ι) (h : (X i * X j : MvPolynomial ι K) = X a * X b) (k : ι) :
    Γ(space ι K, overlap K i j) :=
  (space ι K).presheaf.map (homOfLE (overlap_le K i j a b h)).op
    (sectionEquiv K a (ratio K a k))

abbrev overlapInc := algebraMap (MvPolynomial ι K)
  (Localization.Away (X i * X j : MvPolynomial ι K))

theorem away_clear (a b : ι) (h : (X i * X j : MvPolynomial ι K) = X a * X b) (k : ι) :
    (awayMap (grading ι K) (degree_X K b) h (ratio K a k)).val *
      overlapInc K i j (X i * X j) = overlapInc K i j (X k * X b) := by
  have H : (awayMap (grading ι K) (degree_X K b) h (ratio K a k)).val *
      overlapInc K i j ((X i * X j) ^ 1) = overlapInc K i j (X k * X b ^ 1) := by
    rw [ratio, awayMap_mk, Away.val_mk, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec (Localization.Away (X i * X j : MvPolynomial ι K))
      (X k * X b ^ 1) (⟨(X i * X j) ^ 1, ⟨1, rfl⟩⟩ :
        Submonoid.powers (X i * X j : MvPolynomial ι K))
  rw [pow_one, pow_one] at H
  exact H

theorem ratio_transition (k : ι) :
    ratioRes K i j i j rfl k =
      ratioRes K i j i j rfl j * ratioRes K i j j i (mul_comm _ _) k := by
  unfold ratioRes
  rw [restrict_section K i j i j rfl, restrict_section K i j i j rfl,
    restrict_section K i j j i (mul_comm _ _), ← map_mul (overlapEquiv K i j)]
  apply congrArg (overlapEquiv K i j)
  apply (ext_iff_val _ _).mpr
  rw [val_mul]
  have hu : IsUnit (overlapInc K i j (X i * X j)) := IsLocalization.Away.algebraMap_isUnit _
  apply (hu.pow 2).mul_right_cancel
  rw [pow_two, ← mul_assoc, away_clear K i j i j rfl k, mul_mul_mul_comm,
    away_clear K i j i j rfl j, away_clear K i j j i (mul_comm _ _) k,
    ← map_mul (overlapInc K i j), ← map_mul (overlapInc K i j)]
  exact congrArg (overlapInc K i j) (by ac_rfl)

end
end Q484.Projection.ProjectiveChart

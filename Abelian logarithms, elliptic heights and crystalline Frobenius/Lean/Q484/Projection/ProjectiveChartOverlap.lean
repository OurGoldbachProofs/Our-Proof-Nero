import Q484.Projection.ProjectiveChartRing

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
namespace Q484.Projection.ProjectiveChart
noncomputable section
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {ι : Type} (K : Type) [Field K] (i j : ι)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

abbrev frac := FractionRing (poly K i)
abbrev toFrac := algebraMap (poly K i) (frac K i)
abbrev evalFrac := (toFrac K i).comp (specialize K i)

theorem evalFrac_ne (k : ι) : evalFrac K i (X k) ≠ 0 := by
  intro h
  have e : specialize K i (X k) = 0 :=
    (IsFractionRing.injective (poly K i) (frac K i)) (h.trans (map_zero (toFrac K i)).symm)
  rw [specialize, eval₂Hom_X'] at e
  split at e
  · exact one_ne_zero e
  · exact X_ne_zero _ e

abbrev overlap : (space ι K).Opens := Proj.basicOpen (grading ι K) (X i * X j)

theorem overlap_eq : overlap K i j = U K i ⊓ U K j :=
  Proj.basicOpen_mul (grading ι K) (X i) (X j)

theorem prod_deg : X i * X j ∈ grading ι K (1 + 1) :=
  SetLike.mul_mem_graded (degree_X K i) (degree_X K j)

def overlapEquiv : Away (grading ι K) (X i * X j) ≃+* Γ(space ι K, overlap K i j) :=
  (Proj.basicOpenIsoAway (grading ι K) (X i * X j) (prod_deg K i j)
    (by decide)).commRingCatIsoToRingEquiv

def overlapLift : Localization.Away (X i * X j : MvPolynomial ι K) →+* frac K i :=
  IsLocalization.Away.lift (X i * X j)
    (show IsUnit (evalFrac K i (X i * X j)) by
      rw [map_mul]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero (evalFrac_ne K i i) (evalFrac_ne K i j)))

theorem overlapLift_inc (p : MvPolynomial ι K) :
    overlapLift K i j (algebraMap _ _ p) = evalFrac K i p :=
  IsLocalization.Away.lift_eq _ _ _

def overlapHom : Γ(space ι K, overlap K i j) →+* frac K i :=
  (overlapLift K i j).comp ((algebraMap (Away (grading ι K) (X i * X j))
    (Localization.Away (X i * X j : MvPolynomial ι K))).comp (overlapEquiv K i j).symm.toRingHom)

theorem overlap_section (z : Away (grading ι K) (X i * X j)) :
    overlapHom K i j (overlapEquiv K i j z) = overlapLift K i j z.val := by
  change overlapLift K i j ((overlapEquiv K i j).symm (overlapEquiv K i j z)).val = _
  rw [RingEquiv.symm_apply_apply]

theorem overlap_le (a b : ι) (h : (X i * X j : MvPolynomial ι K) = X a * X b) :
    overlap K i j ≤ U K a := Proj.basicOpen_mono _ _ _ ⟨_, h⟩

theorem restrict_section (a b : ι) (h : (X i * X j : MvPolynomial ι K) = X a * X b)
    (z : chartRing K a) :
    (space ι K).presheaf.map (homOfLE (overlap_le K i j a b h)).op (sectionEquiv K a z) =
      overlapEquiv K i j (awayMap (grading ι K) (degree_X K b) h z) :=
  (ConcreteCategory.congr_hom (Proj.awayMap_awayToSection (grading ι K)
    (degree_X K b) h) z).symm

end
end Q484.Projection.ProjectiveChart

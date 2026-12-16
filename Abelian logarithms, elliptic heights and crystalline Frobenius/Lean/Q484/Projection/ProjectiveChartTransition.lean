import Q484.Projection.ProjectiveChartOverlap
import Q484.Projection.ProjectiveChartEquiv

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
namespace Q484.Projection.ProjectiveChart
noncomputable section
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {ι : Type} (K : Type) [Field K] (i j : ι)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def restrictFrac (a : ι) (h : overlap K i j ≤ U K a) : poly K a →+* frac K i :=
  (overlapHom K i j).comp (((space ι K).presheaf.map (homOfLE h).op).hom.comp
    (chartEquiv K a).toRingHom)

theorem overlap_clear (p : MvPolynomial ι K) (hp : p ∈ grading ι K (1 • (1 + 1 : ℕ))) :
    overlapLift K i j (Away.mk (grading ι K) (prod_deg K i j) 1 p hp).val *
      evalFrac K i (X i * X j) = evalFrac K i p := by
  have H := congrArg (overlapLift K i j)
    (IsLocalization.mk'_spec (Localization.Away (X i * X j : MvPolynomial ι K)) p
      (⟨(X i * X j) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (X i * X j : MvPolynomial ι K)))
  rw [map_mul, overlapLift_inc, overlapLift_inc] at H
  rw [Away.val_mk, Localization.mk_eq_mk']
  simpa only [Subtype.coe_mk, pow_one] using H

theorem restrictFrac_X (a b : ι) (h : (X i * X j : MvPolynomial ι K) = X a * X b)
    (k : {k : ι // k ≠ a}) :
    restrictFrac K i j a (overlap_le K i j a b h) (X k) =
      evalFrac K i (X k.val) / evalFrac K i (X a) := by
  change overlapHom K i j ((space ι K).presheaf.map
    (homOfLE (overlap_le K i j a b h)).op (chartEquiv K a (X k))) = _
  rw [chartEquiv_X, restrict_section K i j a b h, overlap_section, ratio, awayMap_mk]
  apply (eq_div_iff (evalFrac_ne K i a)).mpr
  apply mul_right_cancel₀ (evalFrac_ne K i b)
  rw [mul_assoc, ← map_mul (evalFrac K i)]
  conv => lhs; rhs; rw [← h]
  rw [overlap_clear, pow_one, map_mul (evalFrac K i)]

theorem restrictFrac_C (a b : ι) (h : (X i * X j : MvPolynomial ι K) = X a * X b) (r : K) :
    restrictFrac K i j a (overlap_le K i j a b h) (C r) = toFrac K i (C r) := by
  change overlapHom K i j ((space ι K).presheaf.map
    (homOfLE (overlap_le K i j a b h)).op (chartEquiv K a (C r))) = _
  rw [chartEquiv_C, restrict_section K i j a b h, overlap_section]
  change overlapLift K i j (awayMap (grading ι K) (degree_X K b) h
    (fromZeroRingHom (grading ι K) _ (constants ι K r))).val = _
  rw [awayMap_fromZeroRingHom]
  change overlapLift K i j (algebraMap _ _ (C r : MvPolynomial ι K)) = _
  rw [overlapLift_inc, evalFrac, RingHom.comp_apply, specialize, eval₂Hom_C]

theorem restrictFrac_left (p : poly K i) :
    restrictFrac K i j i (overlap_le K i j i j rfl) p = toFrac K i p := by
  suffices restrictFrac K i j i (overlap_le K i j i j rfl) = toFrac K i from
    DFunLike.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · exact restrictFrac_C K i j i j rfl
  · intro k
    rw [restrictFrac_X K i j i j rfl k]
    simp [evalFrac, specialize, k.property]

def changeChart : poly K j →+* frac K i :=
  eval₂Hom ((toFrac K i).comp C)
    (fun k : {k : ι // k ≠ j} => evalFrac K i (X k.val) / evalFrac K i (X j))

theorem restrictFrac_right (p : poly K j) :
    restrictFrac K i j j (overlap_le K i j j i (mul_comm _ _)) p = changeChart K i j p := by
  suffices restrictFrac K i j j (overlap_le K i j j i (mul_comm _ _)) = changeChart K i j from
    DFunLike.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [changeChart, eval₂Hom_C]
    exact restrictFrac_C K i j j i (mul_comm _ _) a
  · intro k
    rw [changeChart, eval₂Hom_X']
    exact restrictFrac_X K i j j i (mul_comm _ _) k

theorem gluing_changeChart (p : poly K i) (q : poly K j)
    (h : (space ι K).presheaf.map (homOfLE (overlap_le K i j i j rfl)).op
      (chartEquiv K i p) =
        (space ι K).presheaf.map (homOfLE (overlap_le K i j j i (mul_comm _ _))).op
          (chartEquiv K j q)) :
    toFrac K i p = changeChart K i j q := by
  rw [← restrictFrac_left K i j p, ← restrictFrac_right K i j q]
  exact congrArg (overlapHom K i j) h

theorem restrictFrac_inverse (hij : i ≠ j) :
    restrictFrac K i j j (overlap_le K i j j i (mul_comm _ _)) (X ⟨i, hij⟩) =
      1 / toFrac K i (X ⟨j, hij.symm⟩) := by
  rw [restrictFrac_X K i j j i (mul_comm _ _) ⟨i, hij⟩]
  simp [evalFrac, specialize, hij.symm]

theorem restrictFrac_div (k : ι) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    restrictFrac K i j j (overlap_le K i j j i (mul_comm _ _)) (X ⟨k, hkj⟩) =
      toFrac K i (X ⟨k, hki⟩) / toFrac K i (X ⟨j, hij.symm⟩) := by
  rw [restrictFrac_X K i j j i (mul_comm _ _) ⟨k, hkj⟩]
  simp [evalFrac, specialize, hij.symm, hki]

end
end Q484.Projection.ProjectiveChart

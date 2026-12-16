import Q484.Projection.ProjectiveChartRing

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
namespace Q484.Projection.ProjectiveChart
noncomputable section
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {ι : Type} (K : Type) [Field K] (i : ι)

theorem specialize_homogenize (p : poly K i) :
    specializeLoc K i (forgetDegree K i (homogenize K i p)) = p := by
  suffices (specializeLoc K i).comp ((forgetDegree K i).comp (homogenize K i)) =
      RingHom.id (poly K i) from DFunLike.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [homogenize, eval₂Hom_C, forget_scalar, specializeLoc_inc, specialize, eval₂Hom_C]
  · intro k
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [homogenize, eval₂Hom_X', specializeLoc_ratio, specialize, eval₂Hom_X',
      dite_eq_right k.property]

theorem normalized_eval (p : MvPolynomial ι K) (n : ℕ) (hp : p ∈ grading ι K n) :
    inc K i p =
      forgetDegree K i (homogenize K i (specialize K i p)) * inc K i (X i) ^ n := by
  refine scale_homogeneous (inc K i)
    ((forgetDegree K i).comp ((homogenize K i).comp (specialize K i)))
    (inc K i (X i)) ?_ ?_ hp
  · intro a
    simp only [RingHom.comp_apply, specialize, homogenize, eval₂Hom_C, forget_scalar]
  · intro k
    simp only [RingHom.comp_apply]
    by_cases h : k = i
    · subst k
      rw [specialize_self, map_one, map_one, one_mul]
    · rw [specialize, eval₂Hom_X', dite_eq_right h, homogenize, eval₂Hom_X']
      exact clear_ratio K i k

theorem homogenize_specialize (z : chartRing K i) :
    homogenize K i (specializeLoc K i (forgetDegree K i z)) = z := by
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective (grading ι K) (degree_X K i) z
  rw [specializeLoc_mk]
  apply (ext_iff_val _ _).mpr
  have hu : IsUnit (inc K i (X i)) := IsLocalization.Away.algebraMap_isUnit _
  apply (hu.pow n).mul_right_cancel
  exact (normalized_eval K i p n (by simpa using hp)).symm.trans (clear_mk K i n p hp)

def ringEquiv : poly K i ≃+* chartRing K i where
  __ := homogenize K i
  invFun z := specializeLoc K i (forgetDegree K i z)
  left_inv := specialize_homogenize K i
  right_inv := homogenize_specialize K i

/-- The standard affine chart identifies each variable with its homogeneous ratio. -/
def chartEquiv : poly K i ≃+* Γ(space ι K, U K i) :=
  (ringEquiv K i).trans (sectionEquiv K i)

theorem chartEquiv_X (k : {k : ι // k ≠ i}) :
    chartEquiv K i (X k) = sectionEquiv K i (ratio K i k.val) := by
  change sectionEquiv K i (homogenize K i (X k)) = _
  rw [homogenize, eval₂Hom_X']

theorem chartEquiv_C (a : K) :
    chartEquiv K i (C a) = sectionEquiv K i (scalar K i a) := by
  change sectionEquiv K i (homogenize K i (C a)) = _
  rw [homogenize, eval₂Hom_C]

end
end Q484.Projection.ProjectiveChart

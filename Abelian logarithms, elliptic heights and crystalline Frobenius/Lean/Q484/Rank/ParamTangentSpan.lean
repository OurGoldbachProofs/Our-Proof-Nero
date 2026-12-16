import Q484.Geometry.Statement

namespace Q484.Rank
open Q484.Geometry
noncomputable section
attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

variable (A : AbelianVariety ℚ) {ρ : Type} [Fintype ρ] (D : A.parameters ρ)
    (hD : A.goodParameters D) {K : Type} [Field K] [CharZero K]

private theorem paramTangent_lift (φ : K →ₗ[ℚ] ℚ)
    (f : Lie.localRing A.variety A.origin → K)
    (hfadd : ∀ a b, f (a+b) = f a + f b)
    (hfleib : ∀ a b, f (a*b) = algebraMap ℚ K (Lie.augmentation A.variety A.origin a) * f b +
      algebraMap ℚ K (Lie.augmentation A.variety A.origin b) * f a) :
    ∃ v : lieSpace A.variety A.origin, ∀ a, Lie.eval A.variety A.origin v a = φ (f a) := by
  let F : Lie.localRing A.variety A.origin →+ K :=
    { toFun := f
      map_zero' := by
        have h := hfadd 0 0
        rw [zero_add] at h
        exact (add_left_cancel ((add_zero (f 0)).trans h)).symm
      map_add' := hfadd }
  have hone : f 1 = 0 := by
    have h := hfleib 1 1
    simp only [one_mul, map_one] at h
    exact (add_left_cancel ((add_zero (f 1)).trans h)).symm
  let v : Derivation ℚ (Lie.localRing A.variety A.origin) ℚ :=
    { toLinearMap := φ.comp F.toRatLinearMap
      map_one_eq_zero' := by
        change φ (f 1) = 0
        rw [hone, map_zero]
      leibniz' := by
        intro a b
        change φ (f (a*b)) = Lie.augmentation A.variety A.origin a * φ (f b) +
          Lie.augmentation A.variety A.origin b * φ (f a)
        rw [hfleib, ← Algebra.smul_def, ← Algebra.smul_def, map_add, map_smul, map_smul]
        rfl }
  exact ⟨v, fun _ => rfl⟩

include hD in
theorem paramTangent_ext (f g : Lie.localRing A.variety A.origin → K)
    (hfadd : ∀ a b, f (a+b) = f a + f b)
    (hfleib : ∀ a b, f (a*b) = algebraMap ℚ K (Lie.augmentation A.variety A.origin a) * f b +
      algebraMap ℚ K (Lie.augmentation A.variety A.origin b) * f a)
    (hgadd : ∀ a b, g (a+b) = g a + g b)
    (hgleib : ∀ a b, g (a*b) = algebraMap ℚ K (Lie.augmentation A.variety A.origin a) * g b +
      algebraMap ℚ K (Lie.augmentation A.variety A.origin b) * g a)
    (he : ∀ i, f (D.germ i) = g (D.germ i)) : f = g := by
  funext a
  by_contra hn
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ (sub_ne_zero.mpr hn)
  obtain ⟨v,hv⟩ := paramTangent_lift A φ f hfadd hfleib
  obtain ⟨w,hw⟩ := paramTangent_lift A φ g hgadd hgleib
  have hvw : v = w := by
    apply hD.2.1
    funext i
    exact (hv _).trans ((congrArg φ (he i)).trans (hw _).symm)
  apply hφ
  rw [map_sub, ← hv, ← hw, hvw, sub_self]

end
end Q484.Rank

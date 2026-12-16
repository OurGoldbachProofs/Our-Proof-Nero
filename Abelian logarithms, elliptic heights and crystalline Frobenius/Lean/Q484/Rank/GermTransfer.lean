import Q484.Geometry.Statement

namespace Q484.Rank
open Q484.Geometry
noncomputable section

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

variable {K : Type} [Field K] [CharZero K] (A : AbelianVariety ℚ)
    {ρ : Type} [Fintype ρ] (D : A.parameters ρ) (hD : A.goodParameters D)

include hD in
theorem germTransfer_zero (d : Lie.localRing A.variety A.origin →ₗ[ℚ] K)
    (hd : ∀ a b, d (a * b) =
      algebraMap ℚ K (Lie.augmentation A.variety A.origin a) * d b +
      algebraMap ℚ K (Lie.augmentation A.variety A.origin b) * d a)
    (hz : ∀ i, d (D.germ i) = 0) : ∀ a, d a = 0 := by
  intro a
  apply (Module.forall_dual_apply_eq_zero_iff ℚ (d a)).mp
  intro φ
  let t : lieSpace A.variety A.origin :=
    Derivation.mk' (φ.comp d) (by
      intro x y
      change φ (d (x * y)) =
        Lie.augmentation A.variety A.origin x * φ (d y) +
        Lie.augmentation A.variety A.origin y * φ (d x)
      rw [hd, map_add, ← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul]
      rfl)
  have ht : t = 0 := by
    apply hD.2.1
    funext i
    change φ (d (D.germ i)) = 0
    rw [hz, map_zero]
  change Lie.eval A.variety A.origin t a = 0
  rw [ht, map_zero]
  rfl

include hD in
theorem germTransfer_ext (d e : Lie.localRing A.variety A.origin →ₗ[ℚ] K)
    (hd : ∀ a b, d (a * b) =
      algebraMap ℚ K (Lie.augmentation A.variety A.origin a) * d b +
      algebraMap ℚ K (Lie.augmentation A.variety A.origin b) * d a)
    (he : ∀ a b, e (a * b) =
      algebraMap ℚ K (Lie.augmentation A.variety A.origin a) * e b +
      algebraMap ℚ K (Lie.augmentation A.variety A.origin b) * e a)
    (h : ∀ i, d (D.germ i) = e (D.germ i)) : d = e := by
  apply sub_eq_zero.mp
  apply LinearMap.ext
  apply germTransfer_zero A D hD (d - e)
  · intro a b
    simp only [LinearMap.sub_apply, hd, he, mul_sub]
    abel
  · intro i
    exact sub_eq_zero.mpr (h i)

end
end Q484.Rank

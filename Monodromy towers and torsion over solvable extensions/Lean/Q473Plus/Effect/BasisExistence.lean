import Q473Plus.Effect.BasisCertificate

namespace Q473Plus.Effect.BasisCertificate

open Matrix FiniteReduction

variable {r a : ℕ} [NeZero a]

theorem cancel_scale {x y : Fin r → ℤ} (h : a • x = a • y) : x = y := by
  ext i
  have hi := congrFun h i
  rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne a) hi

theorem reduce_surj (z : Fin r → ZMod a) :
    ∃ x : Fin r → ℤ, reduce a (AddEquiv.refl _) x = z := by
  refine ⟨fun i => (z i).val, ?_⟩
  ext i
  change (((z i).val : ℤ) : ZMod a) = z i
  simp

theorem exists_valid (H : AddSubgroup (Fin r → ZMod a)) (s : Finset (Fin r → ZMod a))
    (hs : ∀ z, z ∈ s ↔ z ∈ H) : ∃ B C, Valid s B C := by
  obtain ⟨e⟩ := coordinates H
  let B := ((lift H).subtype.toIntLinearMap.comp e.symm.toLinearMap).toMatrix'
  let C := (e.toLinearMap.comp (scale H)).toMatrix'
  have hB (v : Fin r → ℤ) : B *ᵥ v = (e.symm v).val := by
    unfold B
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hC (v : Fin r → ℤ) : C *ᵥ v = e (scale H v) := by
    unfold C
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have left : B * C = a • (1 : Matrix (Fin r) (Fin r) ℤ) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, hB, hC,
      e.symm_apply_apply, smul_mulVec, one_mulVec]
    rfl
  have right : C * B = a • (1 : Matrix (Fin r) (Fin r) ℤ) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, hC, hB,
      smul_mulVec, one_mulVec]
    have h : scale H (e.symm v).val = a • e.symm v := Subtype.ext rfl
    rw [h, map_nsmul, e.apply_symm_apply]
  refine ⟨B, C, left, right, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := reduce_surj z
  rw [hs, mod_iff]
  change x ∈ lift H ↔ _
  constructor
  · intro hx
    let w : lift H := ⟨x, hx⟩
    have h : scale H x = a • w := Subtype.ext rfl
    exact ⟨e w, by rw [hC, h, map_nsmul]⟩
  · rintro ⟨y, hy⟩
    have hxy : B *ᵥ y = x := by
      apply cancel_scale (a := a)
      rw [← Matrix.mulVec_smul, hy, mulVec_mulVec, left, smul_mulVec, one_mulVec]
    rw [← hxy, hB]
    exact (e.symm y).property

end Q473Plus.Effect.BasisCertificate

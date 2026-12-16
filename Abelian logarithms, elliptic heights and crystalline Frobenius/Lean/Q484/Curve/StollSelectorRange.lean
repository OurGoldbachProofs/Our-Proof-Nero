import Mathlib

namespace Q484.Curve

theorem stollSelectorRange {F I V : Type} [Field F] [CharZero F]
    [AddCommGroup V] [Module F V] {d e : I → ℕ} {g : ℕ}
    (C : V ≃ₗ[F] (Fin g → F))
    (J : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F))
    (D : V →ₗ[F] V) (S : I → Prop) [DecidablePred S] (t : ℤ) (ht : 0 < t)
    (h : ∀ v i b, J (C (D v)) i b = if S i then t • J (C v) i b else 0)
    (x : Fin g → F) :
    x ∈ LinearMap.range (C.toLinearMap.comp D) ↔ ∀ i, ¬ S i → J x i = 0 := by
  constructor
  · rintro ⟨v,rfl⟩ i hi
    funext b
    exact (h v i b).trans (if_neg hi)
  intro hx
  refine ⟨C.symm ((t : F)⁻¹ • x),J.injective ?_⟩
  funext i b
  change J (C (D (C.symm _))) i b = J x i b
  rw [h,C.apply_symm_apply,map_smul,Pi.smul_apply,Pi.smul_apply]
  split
  · rw [← Int.cast_smul_eq_zsmul F,smul_inv_smul₀ (Int.cast_ne_zero.mpr ht.ne')]
  · rename_i hi
    rw [hx i hi]
    rfl

end Q484.Curve

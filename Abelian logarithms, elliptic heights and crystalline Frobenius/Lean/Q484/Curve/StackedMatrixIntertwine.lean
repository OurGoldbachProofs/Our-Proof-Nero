import Mathlib

namespace Q484.Curve
open scoped Matrix Classical
variable {F : Type*} [Field F] {d n : ℕ} {β : Type*}
theorem stackedMatrixIntertwine (T : (Fin d → F) ≃ₗ[F] (β → F)) (b : Fin n → β)
    (ρ : Matrix (Fin d) (Fin d) F) (W : Matrix (Fin n) (Fin n) F)
    (h : ∀ x, (fun v => T (ρ *ᵥ x) (b v)) = W *ᵥ (fun v => T x (b v))) :
    (Matrix.of fun v k => T (Pi.single k 1) (b v)) * ρ =
      W * (Matrix.of fun v k => T (Pi.single k 1) (b v)) := by
  let B : Matrix (Fin n) (Fin d) F := Matrix.of fun v k => T (Pi.single k 1) (b v)
  have hb (x : Fin d → F) : B *ᵥ x = (fun v => T x (b v)) := by
    funext v
    have hx := congrFun (LinearMap.toMatrix'_mulVec T.toLinearMap x) (b v)
    simpa [B, Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply] using hx
  change B * ρ = W * B
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hb, hb, h]
end Q484.Curve

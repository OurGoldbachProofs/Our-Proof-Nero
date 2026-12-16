import Mathlib

namespace Q484.Crystal
open Polynomial

/-- A model over any subalgebra containing the five coefficients and
the inverse discriminant. No localization of the subalgebra is needed. -/
theorem curveModel (k : Type*) [Field k] {L : Type*} [Field L] [Algebra k[X] L]
    (W : WeierstrassCurve L) [W.IsElliptic] :
    ∃ s : Finset L, ∀ B : Subalgebra k[X] L, (∀ x ∈ s, x ∈ B) →
      ∃ W' : WeierstrassCurve B, W'.IsElliptic ∧ W'.map B.val.toRingHom = W := by
  classical
  refine ⟨{W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ⁻¹}, ?_⟩
  intro B h
  let W' : WeierstrassCurve B :=
    ⟨⟨W.a₁, h _ (by simp)⟩, ⟨W.a₂, h _ (by simp)⟩, ⟨W.a₃, h _ (by simp)⟩,
      ⟨W.a₄, h _ (by simp)⟩, ⟨W.a₆, h _ (by simp)⟩⟩
  have hw : W'.map B.val.toRingHom = W := rfl
  refine ⟨W', ⟨?_⟩, hw⟩
  let t : B := ⟨W.Δ⁻¹, h _ (by simp)⟩
  have he : W'.Δ * t = 1 := by
    apply Subtype.ext
    change B.val.toRingHom W'.Δ * W.Δ⁻¹ = 1
    rw [← WeierstrassCurve.map_Δ, hw, mul_inv_cancel₀ W.isUnit_Δ.ne_zero]
  exact ⟨⟨W'.Δ, t, he, (mul_comm t W'.Δ).trans he⟩, rfl⟩

end Q484.Crystal

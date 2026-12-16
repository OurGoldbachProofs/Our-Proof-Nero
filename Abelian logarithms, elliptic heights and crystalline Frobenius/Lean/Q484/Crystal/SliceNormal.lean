import Mathlib

namespace Q484.Crystal
open WeierstrassCurve

theorem slice_normal {K : Type*} [Field K] (W : WeierstrassCurve K)
    (h₂ : (2 : K) ≠ 0) :
    ∃ e : VariableChange K, (e • W).a₁ = 0 ∧ (e • W).a₃ = 0 ∧
      ((3 : K) ≠ 0 → (e • W).a₂ = 0) := by
  let r := -(W.a₂ + (W.a₁ / 2) ^ 2) / 3
  let e : VariableChange K := ⟨1, r, -W.a₁ / 2, -(W.a₃ + r * W.a₁) / 2⟩
  refine ⟨e, ?_, ?_, ?_⟩
  · conv => lhs; whnf
    simp [e] <;> field_simp <;> ring_nf <;> exact mul_zero (1 : K)
  · conv => lhs; whnf
    simp [e] <;> field_simp <;> ring_nf <;> exact mul_zero (1 : K)
  · intro h₃
    conv => lhs; whnf
    simp [e, r] <;> field_simp <;> ring_nf <;> exact mul_zero (1 : K)

end Q484.Crystal

import Mathlib

namespace Q484.Crystal

theorem trace_kernel_action {L U P H : Type*} [Field L] [Field U] [Algebra L U]
    [AddCommGroup P] [Group H] (τ : P → U →ₐ[L] U)
    (h₀ : τ 0 = AlgHom.id L U) (hadd : ∀ p q, τ (p + q) = (τ p).comp (τ q))
    (kernel : H → P) (h₁ : kernel 1 = 0)
    (hmul : ∀ a b, kernel (a * b) = kernel a + kernel b) :
    ∃ _act : MulSemiringAction H U, SMulCommClass H L U ∧
      ∀ (a : H) (z : U), a • z = τ (kernel a) z := by
  let act : MulSemiringAction H U := {
    smul := fun a z => τ (kernel a) z
    smul_one := fun a => map_one (τ (kernel a))
    smul_zero := fun a => map_zero (τ (kernel a))
    smul_add := fun a => map_add (τ (kernel a))
    smul_mul := fun a => map_mul (τ (kernel a))
    one_smul := fun z => by
      change τ (kernel 1) z = z
      rw [h₁,h₀]
      rfl
    mul_smul := fun a b z => by
      change τ (kernel (a * b)) z = τ (kernel a) (τ (kernel b) z)
      rw [hmul,hadd]
      rfl }
  exact ⟨act, ⟨fun a c z => map_smul (τ (kernel a)) c z⟩, fun _ _ => rfl⟩

end Q484.Crystal

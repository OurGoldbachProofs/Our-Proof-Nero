import Mathlib

namespace Q484.Signed
open scoped TensorProduct

/-- Rationalization of an equivariant product decomposition over the p-adic integers. -/
theorem product_baseChange (p : ℕ) [Fact p.Prime] {M U V : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup U] [Module ℤ_[p] U]
    [AddCommGroup V] [Module ℤ_[p] V]
    (E : Module.End ℤ_[p] M) (T : Module.End ℤ_[p] U) (R : Module.End ℤ_[p] V)
    (e : M ≃ₗ[ℤ_[p]] U × V) (h : ∀ x, e (E x) = (T (e x).1, R (e x).2)) :
    ∃ d : (ℚ_[p] ⊗[ℤ_[p]] M) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] U) × (ℚ_[p] ⊗[ℤ_[p]] V),
      ∀ x, d ((E.baseChange ℚ_[p]) x) =
        ((T.baseChange ℚ_[p]) (d x).1, (R.baseChange ℚ_[p]) (d x).2) := by
  refine ⟨(LinearEquiv.baseChange ℤ_[p] ℚ_[p] _ _ e).trans
    (TensorProduct.prodRight ℤ_[p] ℚ_[p] ℚ_[p] U V), ?_⟩
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a m => simp [h]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    simp

end Q484.Signed

import Mathlib

namespace Q484.Tubes
open scoped TensorProduct
open Module

variable {d : ℕ} {V G : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup G]
    (exp : V →+ G) (basis : Module.Basis (Fin d) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V)

noncomputable def label (x : Fin d → ℝ) : G :=
  exp (∑ i, (x i : ℂ) • comparison (1 ⊗ₜ[ℤ] basis i))

theorem label_periodic (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : V))
    (x : Fin d → ℝ) (z : Fin d → ℤ) :
    label exp basis comparison (fun i => x i + (z i : ℝ)) = label exp basis comparison x := by
  unfold label
  simp only [map_sum, Complex.ofReal_add, Complex.ofReal_intCast, add_smul, map_add,
    inc, Int.cast_smul_eq_zsmul, map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [show exp (basis i : V) = 0 from (basis i).property, smul_zero, add_zero]

theorem label_torsion (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : V))
    {N : ℕ} (hN : 0 < N) (j : Fin d → Fin N) :
    N • label exp basis comparison (fun i => (j i).val / (N : ℝ)) = 0 := by
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold label
  rw [← map_nsmul, Finset.smul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [inc, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_natCast, mul_div_cancel₀ _ hn,
    Nat.cast_smul_eq_nsmul, map_nsmul, show exp (basis i : V) = 0 from (basis i).property,
    smul_zero]

end Q484.Tubes


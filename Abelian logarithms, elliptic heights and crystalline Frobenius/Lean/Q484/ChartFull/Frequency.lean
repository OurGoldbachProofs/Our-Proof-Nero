import Q484.Readout.ActualPeriod

namespace Q484.ChartFull
open Q484.Readout Matrix

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ))

noncomputable def frequencyForm (a : Fin n → ℤ) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  (2 * Real.pi * Complex.I : ℂ) •
    ∑ k, (a k : ℂ) • (LinearMap.proj k).comp (e.trans t).symm.toLinearMap

theorem frequency_form (a : Fin n → ℤ) (z : Fin n → ℂ) :
    frequencyForm e t a (periodMatrix e t *ᵥ z) =
      2 * Real.pi * Complex.I * ∑ k, (a k:ℂ)*z k := by
  rw [periodMatrix_apply]
  simp [frequencyForm,LinearMap.sum_apply]

theorem all_frequencies (mark : V) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {Λ : Type} (m : ℕ) (freq : Λ → Option (Fin n) → Fin n → ℤ)
      (a : Λ → ℤ), (∀ u h k, ‖(freq u h k:ℂ)‖ ≤ m) → (∀ u, ‖(a u:ℂ)‖ ≤ m) →
    ∃ (H : Λ → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ) (shift : Λ → ℂ),
      (∀ u h z, H u h (periodMatrix e t *ᵥ z) =
        2 * Real.pi * Complex.I * ∑ k, (freq u h k : ℂ) * z k) ∧
      (∀ u, H u none (t mark) = 2 * Real.pi * Complex.I * a u + shift u) ∧
      (∀ u h k, ‖(freq u h k : ℂ)‖ ≤ L*m) ∧ (∀ u, ‖shift u‖ ≤ L*m) := by
  let z := e.symm mark
  let C := ‖(2 * Real.pi * Complex.I:ℂ)‖
  let L := 1 + C * ((∑ k, ‖z k‖) + 1)
  have hC : 0 ≤ C := norm_nonneg _
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  refine ⟨L,hL,?_⟩
  intro Λ m freq a hf ha
  let H := fun u h => frequencyForm e t (freq u h)
  refine ⟨H, fun u => H u none (t mark) - 2 * Real.pi * Complex.I * a u,
    fun u h => frequency_form e t _,fun u => by ring,
    fun u h k => (hf u h k).trans (le_mul_of_one_le_left (by positivity) hL),?_⟩
  intro u
  have hz : periodMatrix e t *ᵥ z = t mark := by rw [periodMatrix_apply]; simp [z]
  dsimp only [H]
  rw [← hz,frequency_form]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul _ (a u:ℂ)]
  have hs : ‖∑ k, (freq u none k:ℂ) * z k‖ ≤ m * ∑ k, ‖z k‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf u none k) (norm_nonneg _)
  refine (add_le_add (mul_le_mul_of_nonneg_left hs hC)
    (mul_le_mul_of_nonneg_left (ha u) hC)).trans ?_
  unfold L
  linarith [Nat.cast_nonneg (α := ℝ) m]

end Q484.ChartFull



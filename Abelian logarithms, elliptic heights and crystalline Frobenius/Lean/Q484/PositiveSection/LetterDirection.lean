import Q484.Readout.CharacterJet
import Q484.Readout.FibreMass

namespace Q484.PositiveSection
open Q484.Readout Matrix

set_option maxHeartbeats 1000000 in
theorem letterDirection {I V : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] {d : ℕ}
    (period : (I → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (I → ℂ))
    (i : Fin d) (p : Option I → I → Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : Option I → (I → ℂ) →ₗ[ℂ] ℂ)
      (m : Option I → I → ℤ) (δ : ℂ) (L₀ : ℝ),
      (∀ a y, H a (periodMatrix period t *ᵥ y) =
        2 * Real.pi * Complex.I * ∑ k, (m a k : ℂ) * y k) →
      ‖δ‖ ≤ L₀ → (∀ a k, ‖(m a k : ℂ)‖ ≤ L₀) →
      Real.log (Real.exp (2 * ‖δ‖ + ∑ j, ‖characterDirection H δ i p (Pi.single j 1)‖)) ≤
        C * L₀ := by
  let z : Fin d → Fin d → ℂ := fun j => Pi.single j 1
  let y := fun (j : Fin d) (a : Option I) =>
    (period.trans t).symm (fun k => z j (p a k))
  refine ⟨2 + ∑ j, (‖z j i‖ + ∑ a, ‖(2 * Real.pi * Complex.I : ℂ)‖ *
    ∑ k, ‖y j a k‖), by positivity, ?_⟩
  intro H m δ L₀ hp hδ hm
  rw [Real.log_exp, add_mul, Finset.sum_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hδ (by norm_num)) ?_
  refine Finset.sum_le_sum fun j _ => ?_
  change ‖-z j i * δ + ∑ a, H a (fun k => z j (p a k))‖ ≤ _
  rw [add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_left hδ (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    have hy : periodMatrix period t *ᵥ y j a = fun k => z j (p a k) := by
      rw [periodMatrix_apply]
      exact (period.trans t).apply_symm_apply _
    rw [← hy, hp, norm_mul, mul_assoc _ _ L₀]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hm a k) (norm_nonneg _)

set_option maxHeartbeats 1000000 in
theorem letterDirectionUniform {I V : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V]
    (period : (I → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (I → ℂ)) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin d) (p : Option I → I → Fin d)
      (H : Option I → (I → ℂ) →ₗ[ℂ] ℂ)
      (m : Option I → I → ℤ) (δ : ℂ) (L₀ : ℝ),
      (∀ a y, H a (periodMatrix period t *ᵥ y) =
        2 * Real.pi * Complex.I * ∑ k, (m a k : ℂ) * y k) →
      ‖δ‖ ≤ L₀ → (∀ a k, ‖(m a k : ℂ)‖ ≤ L₀) →
      2 * ‖δ‖ + (∑ j, ‖characterDirection H δ i p (Pi.single j 1)‖) ≤ C * L₀ := by
  classical
  choose C hC hbound using (letterDirection (d := d) period t)
  refine ⟨∑ i, ∑ p, C i p, Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun p _ => hC i p, ?_⟩
  intro i p H m δ L₀ hp hδ hm
  have h := hbound i p H m δ L₀ hp hδ hm
  rw [Real.log_exp] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans hδ))
  have hi : C i p ≤ ∑ q, C i q :=
    Finset.single_le_sum (f := C i) (fun q _ => hC i q) (Finset.mem_univ p)
  exact hi.trans (Finset.single_le_sum (f := fun j => ∑ q, C j q)
    (fun j _ => Finset.sum_nonneg fun q _ => hC j q) (Finset.mem_univ i))

end Q484.PositiveSection

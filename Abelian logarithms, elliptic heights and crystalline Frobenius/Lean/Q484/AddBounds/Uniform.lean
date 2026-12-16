import Q484.AddBounds.Eval

namespace Q484.AddBounds
open MvPolynomial

variable {α ι K L : Type*} [Fintype α] [Field K]

/-- A single bound for all representatives on all normalized charts. -/
theorem uniform_eval [NormedField L] [Algebra K L] (p : α → MvPolynomial ι K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a (x : ι → L), (∀ i, ‖x i‖ ≤ 1) →
      ‖MvPolynomial.aeval x (p a)‖ ≤ C := by
  classical
  let b := fun a => ∑ d ∈ (p a).support, ‖algebraMap K L ((p a).coeff d)‖
  have hb (a : α) : 0 ≤ b a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨1 + ∑ a, b a, le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hb a), ?_⟩
  intro a x hx
  exact (aeval_norm_le (p a) x hx).trans
    ((Finset.single_le_sum (f := b) (fun i _ => hb i) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_left zero_le_one))

/-- The same constant works for every complex embedding of the number field. -/
theorem uniform_eval_complex [NumberField K] (p : α → MvPolynomial ι K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (τ : K →+* ℂ) a (x : ι → ℂ), (∀ i, ‖x i‖ ≤ 1) →
      ‖MvPolynomial.aeval x (MvPolynomial.map τ (p a))‖ ≤ C := by
  classical
  letI := Fintype.ofFinite (K →ₐ[ℚ] ℂ)
  obtain ⟨C, hC, h⟩ := uniform_eval (L := ℂ)
    (fun t : (K →ₐ[ℚ] ℂ) × α => MvPolynomial.map t.1.toRingHom (p t.2))
  exact ⟨C, hC, fun τ a x hx => h (τ.toRatAlgHom, a) x hx⟩

end Q484.AddBounds

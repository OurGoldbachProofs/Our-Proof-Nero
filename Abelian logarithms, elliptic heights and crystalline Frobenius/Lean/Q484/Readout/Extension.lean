import Mathlib

namespace Q484.Readout
open MvPolynomial

theorem eval_zero_of_integral {ι : Type} (p : MvPolynomial ι ℂ)
    (h : ∀ u : ι → ℤ, eval (fun i => (u i : ℂ)) p = 0) (z : ι → ℂ) :
    eval z p = 0 := by
  have hp : p = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (fun n : ℤ => (n : ℂ)))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective)
    intro x hx
    have hh : ∀ i, ∃ n : ℤ, (n : ℂ) = x i := fun i => hx i (Set.mem_univ i)
    choose a ha using hh
    rw [map_zero, ← funext ha]
    exact h a
  rw [hp, map_zero]

/-- Test membership by each linear functional vanishing on the subspace. -/
theorem eval_mem_of_integral {ι σ : Type} [Fintype σ]
    (W : Submodule ℂ (σ → ℂ)) (p : σ → MvPolynomial ι ℂ)
    (h : ∀ u : ι → ℤ, (fun j => eval (fun i => (u i : ℂ)) (p j)) ∈ W)
    (z : ι → ℂ) : (fun j => eval z (p j)) ∈ W := by
  classical
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
  intro φ hφ
  let q : MvPolynomial ι ℂ := ∑ j, p j * C (φ (Pi.single j 1))
  have hq (x : ι → ℂ) : eval x q = φ (fun j => eval x (p j)) := by
    have hs : (∑ j, eval x (p j) • (Pi.single j 1 : σ → ℂ)) =
        (fun j => eval x (p j)) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← hs]
    simp only [q, map_sum, map_mul, eval_C, map_smul, smul_eq_mul]
  rw [← hq]
  apply eval_zero_of_integral
  intro u
  rw [hq]
  exact (W.mem_dualAnnihilator φ).mp hφ _ (h u)

end Q484.Readout

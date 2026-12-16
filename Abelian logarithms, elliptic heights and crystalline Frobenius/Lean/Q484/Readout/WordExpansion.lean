import Mathlib

namespace Q484.Readout

variable {n d : ℕ}
  (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ)
  (z : Fin d → ℂ)

private theorem wordTerm_eq (a : Fin n → Fin d) :
    p (fun j => z (a j) • (Pi.single (a j) 1 : Fin d → ℂ)) =
      p (fun j => Pi.single (a j) 1) * ∏ j, z (a j) := by
  rw [mul_comm]
  simpa only [smul_eq_mul, RingHom.id_apply] using!
    p.toMultilinearMap.map_smul_univ (fun j => z (a j))
      (fun j => Pi.single (a j) 1)

theorem wordExpansion :
    p (fun _ => z) = ∑ a : Fin n → Fin d,
      p (fun j => Pi.single (a j) 1) * ∏ j, z (a j) := by
  have h : ∑ i : Fin d, z i • (Pi.single i 1 : Fin d → ℂ) = z := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_apply, hi, Ne.symm hi]
    · simp
  have hs := p.toMultilinearMap.map_sum
    (fun (_ : Fin n) (i : Fin d) => z i • (Pi.single i 1 : Fin d → ℂ))
  simp only [h] at hs
  refine hs.trans ?_
  exact Finset.sum_congr rfl (fun a _ => wordTerm_eq p z a)

theorem wordTerm_norm_le (a : Fin n → Fin d) :
    ‖p (fun j => Pi.single (a j) 1) * ∏ j, z (a j)‖ ≤ ‖p‖ * ‖z‖ ^ n := by
  rw [← wordTerm_eq p z a]
  refine (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc
    _ ≤ ∏ _j : Fin n, ‖z‖ := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
      intro j _
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
      intro i
      by_cases hi : i = a j
      · subst i
        simpa using (norm_le_pi_norm z (a j))
      · simp [Pi.single_apply, hi, Ne.symm hi]
    _ = _ := by simp

end Q484.Readout

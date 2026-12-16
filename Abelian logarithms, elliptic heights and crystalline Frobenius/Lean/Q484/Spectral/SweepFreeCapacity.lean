import Q484.Spectral.SweepBoundary

namespace Q484.Spectral

variable {r : ℕ} {I : Type*} [Fintype I]

/-- Total boundary bits including the output port of each check. -/
noncomputable def sweepFreeCapacity (R : ℕ) (sites : I → Finset (Fin r))
    (bits : I → ℝ) : ℝ :=
  ∑ a, ∑ j ∈ sites a,
    (((freeChecks R (sites a) j) ×ˢ (Finset.univ : Finset (Fin (R ^ 3)))).card : ℝ) *
      bits a

theorem sweepFreeCapacity_split (R : ℕ) (sites : I → Finset (Fin r))
    (bits : I → ℝ) (star : I → Fin r) (hstar : ∀ a, star a ∈ sites a) :
    sweepFreeCapacity R sites bits = sweepCapacity R sites bits star +
      ∑ a, (((freeChecks R (sites a) (star a)) ×ˢ
        (Finset.univ : Finset (Fin (R ^ 3)))).card : ℝ) * bits a := by
  unfold sweepFreeCapacity sweepCapacity
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ =>
    (Finset.sum_erase_add _ _ (hstar a)).symm

theorem sweepFreeCapacity_bound (R : ℕ) (sites : I → Finset (Fin r))
    (bits : I → ℝ) (hb : ∀ a, 0 ≤ bits a) :
    sweepFreeCapacity R sites bits ≤
      (∑ a, ((sites a).card : ℝ) * r * bits a) * (R : ℝ) ^ (r + 2) := by
  unfold sweepFreeCapacity
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  calc
    _ ≤ ∑ _j ∈ sites a, ((r : ℝ) * (R : ℝ) ^ (r + 2)) * bits a := by
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (hb a)
      exact_mod_cast parallel_freeChecks_card_le R (sites a) j hj
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem sweepFreeCapacity_isBigO (sites : I → Finset (Fin r))
    (bits : I → ℝ) (hb : ∀ a, 0 ≤ bits a) :
    Asymptotics.IsBigO Filter.atTop (fun R : ℕ => sweepFreeCapacity R sites bits)
      (fun R : ℕ => (R : ℝ) ^ (r + 2)) := by
  refine Asymptotics.IsBigO.of_bound (∑ a, ((sites a).card : ℝ) * r * bits a)
    (Filter.Eventually.of_forall fun R => ?_)
  have hn : 0 ≤ sweepFreeCapacity R sites bits :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (hb a)
  rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg (by positivity : 0 ≤ (R : ℝ) ^ (r + 2))]
  exact sweepFreeCapacity_bound R sites bits hb

end Q484.Spectral

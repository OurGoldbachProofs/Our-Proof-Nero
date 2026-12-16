import Q484.Spectral.Boundary

namespace Q484.Spectral

variable {r : ℕ} {I : Type*} [Fintype I]

theorem parallelBox_card (R r : ℕ) :
    Fintype.card ((Fin r → Fin R) × Fin (R ^ 3)) = R ^ (r + 3) := by
  simp [pow_add]

noncomputable def sweepCapacity (R : ℕ) (sites : I → Finset (Fin r))
    (bits : I → ℝ) (star : I → Fin r) : ℝ :=
  ∑ a, ∑ j ∈ (sites a).erase (star a),
    (((freeChecks R (sites a) j) ×ˢ (Finset.univ : Finset (Fin (R ^ 3)))).card : ℝ) *
      bits a

theorem sweepCapacity_eq (R : ℕ) (sites : I → Finset (Fin r))
    (bits : I → ℝ) (star : I → Fin r) (hstar : ∀ a, star a ∈ sites a) :
    sweepCapacity R sites bits star =
      ∑ a, (((sites a).card - 1 : ℕ) : ℝ) *
        ((((reachedChecks R (sites a)).card - R ^ r : ℕ) : ℝ) * (R : ℝ)^3 * bits a) := by
  unfold sweepCapacity
  refine Finset.sum_congr rfl fun a _ => ?_
  have h (j : Fin r) (hj : j ∈ (sites a).erase (star a)) :
      suppliedChecks R j ⊆ reachedChecks R (sites a) :=
    fun _ hy => Finset.mem_biUnion.mpr ⟨j, (Finset.mem_erase.mp hj).2, hy⟩
  rw [← Finset.card_erase_of_mem (hstar a), ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, freeChecks,
    Finset.card_sdiff_of_subset (h j hj), suppliedChecks_card, Nat.cast_mul, Nat.cast_pow]

theorem sweepCapacity_bound (R : ℕ) (sites : I → Finset (Fin r))
    (bits : I → ℝ) (hb : ∀ a, 0 ≤ bits a) (star : I → Fin r) :
    sweepCapacity R sites bits star ≤
      (∑ a, ((sites a).card : ℝ) * r * bits a) * (R : ℝ) ^ (r + 2) := by
  unfold sweepCapacity
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  calc
    _ ≤ ∑ _j ∈ (sites a).erase (star a), ((r : ℝ) * (R : ℝ) ^ (r + 2)) * bits a := by
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (hb a)
      exact_mod_cast parallel_freeChecks_card_le R (sites a) j (Finset.mem_erase.mp hj).2
    _ ≤ ((sites a).card : ℝ) * (((r : ℝ) * (R : ℝ) ^ (r + 2)) * bits a) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have := hb a
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Finset.card_le_card (Finset.erase_subset _ _))) (by positivity)
    _ = _ := by ring

end Q484.Spectral

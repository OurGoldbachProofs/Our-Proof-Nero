import Mathlib

open Filter Topology Module

namespace Q473Plus.Volume

/-- The two generic-basis embeddings after twisting and taking sections.
The auxiliary spaces can have unrelated lower-order corrections. -/
theorem volume_of_rank_embeddings (d : ℕ)
    (lower upper pull : ℕ → Type)
    [∀ k, AddCommGroup (lower k)] [∀ k, Module ℂ (lower k)]
    [∀ k, FiniteDimensional ℂ (lower k)]
    [∀ k, AddCommGroup (upper k)] [∀ k, Module ℂ (upper k)]
    [∀ k, FiniteDimensional ℂ (upper k)]
    [∀ k, AddCommGroup (pull k)] [∀ k, Module ℂ (pull k)]
    [∀ k, FiniteDimensional ℂ (pull k)]
    (left : ∀ k, (Fin d → lower k) →ₗ[ℂ] pull k)
    (right : ∀ k, pull k →ₗ[ℂ] (Fin d → upper k))
    (hl : ∀ k, Function.Injective (left k))
    (hr : ∀ k, Function.Injective (right k))
    {base : ℝ} {scale : ℕ → ℝ} (hp : ∀ k, 0 ≤ scale k)
    (hlo : Tendsto (fun k => scale k * finrank ℂ (lower k)) atTop (𝓝 base))
    (hup : Tendsto (fun k => scale k * finrank ℂ (upper k)) atTop (𝓝 base)) :
    Tendsto (fun k => scale k * finrank ℂ (pull k)) atTop (𝓝 (d * base)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hlo.const_mul (d : ℝ)) (hup.const_mul (d : ℝ)) ?_ ?_
  · intro k
    have h := LinearMap.finrank_le_finrank_of_injective (hl k)
    have h' : d * finrank ℂ (lower k) ≤ finrank ℂ (pull k) := by
      simpa [Module.finrank_pi_fintype] using h
    change (d : ℝ) * (scale k * finrank ℂ (lower k)) ≤ _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h') (hp k)
  · intro k
    have h := LinearMap.finrank_le_finrank_of_injective (hr k)
    have h' : finrank ℂ (pull k) ≤ d * finrank ℂ (upper k) := by
      simpa [Module.finrank_pi_fintype] using h
    change _ ≤ (d : ℝ) * (scale k * finrank ℂ (upper k))
    rw [mul_left_comm (d : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h') (hp k)

/-- Positive asymptotic growth upstairs descends by the upper embedding. -/
theorem big_of_growth_injection {source pull : ℕ → ℝ} {growth base : ℝ}
    {d : ℕ} (hg : 0 < growth)
    (hs : Tendsto source atTop (𝓝 growth))
    (ht : Tendsto pull atTop (𝓝 ((d : ℝ) * base)))
    (hinj : ∀ᶠ k in atTop, source k ≤ pull k) : 0 < base := by
  have h := hg.trans_le (le_of_tendsto_of_tendsto hs ht hinj)
  by_contra! hn
  exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)

end Q473Plus.Volume

import Mathlib

namespace Q484.Mixed

theorem common_norm_scale {T : Type*} [Fintype T] (a : T → ℝ) (P : ℝ)
    (h : ∀ i, ∃ e : ℕ, 0 < e ∧ ∃ v : ℤ, a i ^ e = P ^ v) :
    ∃ e : ℕ, 0 < e ∧ ∃ v : T → ℤ, ∀ i, a i ^ e = P ^ (v i) := by
  classical
  choose e he using h
  have hd : ∀ i, ∃ d : ℕ, (∏ k, e k) = e i * d := by
    intro i
    exact Finset.dvd_prod_of_mem e (Finset.mem_univ i)
  choose d hd' using hd
  have hv : ∀ i, ∃ v : ℤ, a i ^ (∏ k, e k) = P ^ v := by
    intro i
    obtain ⟨v, hv⟩ := (he i).2
    refine ⟨v * (d i : ℤ), ?_⟩
    rw [hd' i, pow_mul, hv, zpow_mul, zpow_natCast]
  choose v hv' using hv
  exact ⟨∏ k, e k, Finset.prod_pos (fun i _ => (he i).1), v, hv'⟩

end Q484.Mixed

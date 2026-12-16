import Q473Plus.Surface.WeightedError

namespace Q473Plus.Surface
open Filter Topology
variable {I : Type*} [Fintype I]

theorem weightedError_open (p n : ℕ) [Fact p.Prime] (w : I → ℤ) (t : ℕ) :
    IsOpen (weightedError p n w t : Set (Matrix I I ℤ_[p])) := by
  apply (weightedError p n w t).toAddSubgroup.isOpen_of_mem_nhds (g := (0 : Matrix I I ℤ_[p]))
  change ∀ᶠ X : Matrix I I ℤ_[p] in 𝓝 0, ∀ i j, ∃ k : ℕ,
    (t : ℤ) ≤ (max n 1 : ℕ) * (k : ℤ) + w j - w i ∧ (p : ℤ_[p])^k ∣ X i j
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  obtain ⟨k,hk,_⟩ := (weightedError p n w t).zero_mem i j
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have ct : Continuous (fun X : Matrix I I ℤ_[p] => ‖X i j‖) :=
    (continuous_id.matrix_elem i j).norm
  have op := isOpen_lt ct (continuous_const (y := (p : ℝ)^(-(k : ℤ)+1)))
  filter_upwards [op.mem_nhds (show ‖(0 : Matrix I I ℤ_[p]) i j‖ < (p : ℝ)^(-(k : ℤ)+1)
    from by simp only [Matrix.zero_apply,norm_zero]; positivity)] with X hx
  refine ⟨k,hk,?_⟩
  rw [← Ideal.mem_span_singleton,← PadicInt.norm_le_pow_iff_mem_span_pow,
    PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
  exact hx

theorem weightedError_closed (p n : ℕ) [Fact p.Prime] (w : I → ℤ) (t : ℕ) :
    IsClosed (weightedError p n w t : Set (Matrix I I ℤ_[p])) :=
  (weightedError p n w t).toAddSubgroup.isClosed_of_isOpen (weightedError_open p n w t)

end Q473Plus.Surface

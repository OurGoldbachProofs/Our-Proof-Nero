import Q473Plus.Surface.Continuous

namespace Q473Plus.Surface
open NormedSpace Matrix Q473Plus.Exact Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

theorem integral_exp_action (x : A)
    (small : x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (M : Matrix (Fin 4) (Fin 4) ℤ_[p])
    (div : ∃ N : Matrix (Fin 4) (Fin 4) ℤ_[p], M = (p : ℤ_[p]) • N)
    (X Y : Fin 4 → ℤ_[p])
    (e : (Fin 4 → ℤ_[p]) →+ (Fin 4 → ℚ_[p])) (ce : Continuous e)
    (ie : Function.Injective e)
    (act : A →L[ℚ_[p]] (Fin 4 → ℚ_[p]))
    (powers : ∀ n : ℕ, act (x^n) = e (M^n *ᵥ X))
    (value : act (exp x) = e Y) :
    ∃ f : ℕ → Fin 4 → ℤ_[p], HasSum f (Y - X - M *ᵥ X) ∧
      ∀ n : ℕ, (Nat.factorial (n+2) : ℤ_[p]) • f n = M^(n+2) *ᵥ X := by
  have terms (n : ℕ) : ∃ W : Fin 4 → ℤ_[p], (Nat.factorial n : ℤ_[p]) • W = M^n *ᵥ X := by
    obtain ⟨N,rfl⟩ := div
    obtain ⟨u,hu⟩ := padicFactor (p := p) (Nat.factorial n) (Nat.factorial_pos _)
    let k := multiplicity p (Nat.factorial n)
    have h : k ≤ n := multiplicity_factorial_le p n
    refine ⟨(↑(u⁻¹) : ℤ_[p]) • ((p : ℤ_[p])^(n-k) • (N^n *ᵥ X)),?_⟩
    rw [hu,smul_pow,smul_mulVec,smul_smul, mul_assoc,Units.mul_inv, mul_one,
      smul_smul,← pow_add,Nat.add_sub_of_le h]
  choose t ht using terms
  have sum : HasSum (fun n => e (t n)) (e Y) := by
    have s := (expSeries_hasSum_exp_of_mem_ball' x small).map act act.continuous
    rw [value] at s
    have eq (n : ℕ) : act ((Nat.factorial n : ℚ_[p])⁻¹ • x^n) = e (t n) := by
      rw [map_smul,powers,← ht, Nat.cast_smul_eq_nsmul, map_nsmul,
        ← Nat.cast_smul_eq_nsmul ℚ_[p], inv_smul_smul₀]
      exact_mod_cast (Nat.factorial_pos n).ne'
    simpa only [Function.comp_def,eq] using s
  have st : HasSum t Y := by
    apply (ce.isClosedEmbedding ie).isEmbedding.tendsto_nhds_iff.mpr
    simpa only [Function.comp_def,map_sum] using
      (show Filter.Tendsto (fun s : Finset ℕ => ∑ n ∈ s, e (t n)) (SummationFilter.unconditional ℕ).filter
        (nhds (e Y)) from sum)
  have h0 : t 0 = X := by simpa using ht 0
  have h1 : t 1 = M *ᵥ X := by simpa using ht 1
  refine ⟨fun n => t (n+2),?_,fun n => ht (n+2)⟩
  simpa [Finset.sum_range_succ,h0,h1,sub_sub] using (hasSum_nat_add_iff' 2).mpr st

end Q473Plus.Surface


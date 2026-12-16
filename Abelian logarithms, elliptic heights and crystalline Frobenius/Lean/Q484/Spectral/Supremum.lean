import Q484.Spectral.DirectSum

namespace Q484.Spectral

open Real
open scoped Classical

/-- §13. A direct sum costs at most the largest bound plus the selector
scale times log₂ of the number of summands. A zero summand is allowed. -/
theorem log_sum_cost {J : Type*} [Fintype J] [Nonempty J]
    (a M v : ℝ) (f : J → ℝ) (ha : 0 < a) (hv : 0 < v)
    (hs : v ≤ ∑ j, f j)
    (hf : ∀ j, f j ≤ exp (M * log 2 / a)) :
    a * (log v / log 2) ≤ M + a * (log (Fintype.card J) / log 2) := by
  have hn : 0 < (Fintype.card J : ℝ) := by positivity
  have ht : v ≤ (Fintype.card J : ℝ) * exp (M * log 2 / a) := by
    refine hs.trans ?_
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hf j))
  have hlog := Real.log_le_log hv ht
  rw [Real.log_mul hn.ne' (exp_pos _).ne', Real.log_exp] at hlog
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have hb := mul_le_mul_of_nonneg_right hlog ha.le
  rw [add_mul, div_mul_cancel₀ _ ha.ne'] at hb
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_le_iff_le_add,
    ← sub_div, div_le_iff₀ hl]
  linarith only [hb]

/-- The supremum is taken after applying the ordinary restriction and
block-sum laws separately to every compatible system. -/
theorem spectral_sup_sum {S J Ω : Type*} [Fintype S] [Fintype J]
    [Nonempty J] [Nonempty Ω] {d : S → Type*} [∀ i, Fintype (d i)]
    (T : J → (∀ i, d i) → ℂ)
    (φ : Ω → ((∀ i, d i) → ℂ) → ℝ)
    (ψ : Ω → ((∀ i, J × d i) → ℂ) → ℝ)
    (mono : ∀ ω (A : ∀ i, Matrix (d i) (J × d i) ℂ) V,
      φ ω (contractSites A V) ≤ ψ ω V)
    (add : ∀ ω U, ψ ω (blockTensor U) = ∑ j, φ ω (U j))
    (a M : ℝ) (ha : 0 < a) (hv : ∀ ω, 0 < φ ω (∑ j, T j))
    (hf : ∀ ω j, φ ω (T j) ≤ exp (M * log 2 / a)) :
    (⨆ ω, a * (log (φ ω (∑ j, T j)) / log 2)) ≤
      M + a * (log (Fintype.card J) / log 2) := by
  refine ciSup_le fun ω => ?_
  exact log_sum_cost a M _ (fun j => φ ω (T j)) ha (hv ω)
    (spectral_sum_le T (φ ω) (ψ ω) (mono ω) (add ω)) (hf ω)

end Q484.Spectral

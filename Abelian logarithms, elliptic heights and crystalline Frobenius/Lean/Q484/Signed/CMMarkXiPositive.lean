import Q484.Signed.CMMarkWeightedJet
import Q484.Signed.CMMarkTaylorShift

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField

variable {I J F K : Type} [Field F] [NumberField F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut r : ℕ} {A B : ℝ}

theorem cm_mark_xi_positive (ξ : MarkIndex I J) (c : I → F) (σ : F →+* K)
    (x : MarkParam I J → K) (R : MarkParam I J → ℝ)
    (d : ℕ → F) (y : F) (L : ℕ)
    (hd : ∀ n, ∃ z : 𝓞 F, ((base^(n+r) : ℕ) : F) * d n = algebraMap (𝓞 F) F z)
    (hy : ∃ z : 𝓞 F, (N : F) * y = algebraMap (𝓞 F) F z)
    (hf : 1 ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hd' : ∀ n, ‖σ (d n)‖ ≤ A * B^n)
    (hy' : ‖σ y‖ * B * (p : ℝ) * R (.inl ξ) ≤ 1)
    {m : ℕ} (axis : Fin m) (t : Fin m → ℕ) (ht : t ≠ 0) :
    MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut
      (r * ∑ i, t i) (1 * ∑ i, t i) ((A * (B * (p : ℝ)))^(∑ i, t i))
      (Matrix.of fun (_ _ : Unit) => if ∀ i, i ≠ axis → t i = 0 then
        ∑ j : Fin (L+1), σ (cmMarkTaylorCoeff d y (∑ i, t i) j.val) * x (.inl ξ)^j.val
        else 0) := by
  have hpos : 1 ≤ ∑ i, t i := by
    by_contra! h
    apply ht
    ext i
    have hle : t i ≤ ∑ j, t j :=
      Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact Nat.eq_zero_of_le_zero (hle.trans (Nat.lt_one_iff.mp h).le)
  by_cases h : ∀ i, i ≠ axis → t i = 0
  · simp only [ite_eq_left h, one_mul]
    apply (cm_mark_taylor_shift (cut := cut) p ξ c σ x R d y (∑ i, t i) L
      hd hy hf hR hξ (zero_le_one.trans hA) hB hd' hy').mono
    · exact Nat.le_mul_of_pos_right _ hpos
    · exact le_rfl
    · rw [mul_pow A]
      have he : A ≤ A^(∑ i, t i) := by
        simpa only [pow_one] using pow_le_pow_right₀ hA hpos
      exact mul_le_mul_of_nonneg_right he (by positivity)
  · simp only [ite_eq_right h]
    exact cm_mark_zero_entry (by positivity)

end Q484.Signed

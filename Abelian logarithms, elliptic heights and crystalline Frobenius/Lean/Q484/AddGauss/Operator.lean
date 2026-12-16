import Q484.Local.GeneratedRadius

open Q484.Local
namespace Q484.AddGauss

variable {K R σ : Type*} [NormedField K] [CommRing R] [Algebra K R] {d : ℕ}

/-- All divided iterates of finitely many derivations share one radius
on the weighted algebra, before evaluation at any point. -/
theorem operatorRadius (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [Fintype σ]
    (X : σ → R) (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (D : Fin d → R →+ R)
    (constants : ∀ i (a : K), D i (algebraMap K R a) = 0)
    (leibniz : ∀ i a b, D i (a*b) = D i a * b + a * D i b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i : Fin d) (n : ℕ) (f : R) (s : ℝ),
      ChartBound (K := K) X w f s →
      ChartBound (K := K) X w (algebraMap K R (n.factorial : K)⁻¹ * (D i)^[n] f)
        (s * (δ⁻¹)^n) := by
  choose B hb dx using fun i => generatedDerivativeBound X w hw gen (D i)
  have hsum : 0 ≤ ∑ i, B i := Finset.sum_nonneg (fun i _ => hb i)
  refine ⟨((∑ i, B i) * (p : ℝ) + 1)⁻¹, by positivity, ?_⟩
  intro i n f s h
  have hs := chartBound_nonneg (fun j => (hw j).le) h
  have he := chartBound_iterate (D i) (constants i) (leibniz i) (hb i) (dx i) h n
  apply ((ChartBound.scalar (X := X) (w := w) (n.factorial : K)⁻¹).mul he).enlarge
  rw [inv_inv]
  have hi : B i ≤ ∑ j, B j :=
    Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)
  have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ (p : ℝ)^n * (s * B i ^ n) :=
      mul_le_mul_of_nonneg_right (local_inverse_factorial_le p K n)
        (mul_nonneg hs (pow_nonneg (hb i) n))
    _ = s * (B i * (p : ℝ))^n := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (hb i) hp)
        ((mul_le_mul_of_nonneg_right hi hp).trans (le_add_of_nonneg_right zero_le_one)) n) hs

end Q484.AddGauss

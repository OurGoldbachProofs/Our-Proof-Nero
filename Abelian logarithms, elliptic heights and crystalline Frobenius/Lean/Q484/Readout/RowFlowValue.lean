import Q484.Readout.AlgebraicJet
import Q484.Smooth.SimplexMass

namespace Q484.Readout
open Q484.Smooth MvPolynomial

theorem rowFlowPolynomial {ρ : Type} (p : MvPolynomial ρ ℂ) (x : ρ → ℂ)
    {H M : ℝ} {d : ℕ} (hH : 1 ≤ H) (hx : ∀ i, ‖x i‖ ≤ H)
    (hd : p.totalDegree ≤ d) (hm : simplexMass p ≤ M) :
    ‖eval x p‖ ≤ M * H ^ d := by
  classical
  have hh : 0 ≤ H := zero_le_one.trans hH
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (pow_nonneg hh d))
  rw [MvPolynomial.eval_eq, simplexMass, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m h => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change ‖∏ j ∈ m.support, x j ^ m j‖ ≤ H ^ d
  rw [norm_prod]
  calc
    _ ≤ ∏ j ∈ m.support, H ^ m j := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hx j) _
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ hH ((le_totalDegree h).trans hd)

theorem rowFlowValue {L R : Type} [Field L] {n : ℕ}
    (ψ : L →+* ℂ) (D : Fin n → R → R) (ev : R → L) (s : R)
    {H B : ℝ} {a : ℕ} (hH : 1 ≤ H) (hB : 0 ≤ B)
    (hw : ∀ m (u : Fin m → Fin n), ‖ψ (ev (wordDeriv D u s))‖ ≤
      B ^ m * (m.factorial : ℝ) * H ^ (1 + a * m))
    (k : Fin n → ℕ) :
    ‖ψ (algebraicJet D ev s k)‖ ≤ H * (B * H ^ a * n) ^ (∑ i, k i) := by
  classical
  have hh : 0 ≤ H := zero_le_one.trans hH
  let m := ∑ i, k i
  unfold algebraicJet wordCoefficient
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _u : Fin m → Fin n, H * (B * H ^ a) ^ m := by
      refine Finset.sum_le_sum fun u _ => ?_
      split
      · rw [map_div₀, map_natCast, norm_div, Complex.norm_natCast]
        apply (div_le_iff₀ (by positivity : 0 < (m.factorial : ℝ))).mpr
        refine (hw m u).trans_eq ?_
        rw [pow_add, pow_one, pow_mul, mul_pow]
        ring
      · rw [map_zero, norm_zero]
        positivity
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_pow (B * H ^ a)]
      unfold m
      ring

end Q484.Readout

import Q484.Quant.Support
import Q484.Criterion.WholeOpBound

namespace Q484.ChartPhysical
open MvPolynomial NumberField

theorem signedValue {n : ℕ} {F : Type*} [Field F] [NumberField F]
    (p : MvPolynomial (Fin n) F) {S B : ℝ}
    (hd : (p.totalDegree:ℝ) ≤ S)
    (hc : ∀ τ : InfinitePlace F, ∀ a, ‖τ.embedding (p.coeff a)‖ ≤ Real.exp S)
    (ψ : F →+* ℂ) (z : Fin n → ℤ) (hz : ∀ i, |(z i:ℝ)| ≤ B) (hB : 1 ≤ B) :
    ‖ψ (eval (fun i => (z i:F)) p)‖ ≤ (S+1)^n * Real.exp S * B^S := by
  have hs : 0 ≤ S := (Nat.cast_nonneg _).trans hd
  have hcard : (p.support.card:ℝ) ≤ (S+1)^n := by
    have h := Q484.Quant.supportCardBound p le_rfl
    rw [Fintype.card_fin] at h
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (add_le_add hd (le_refl 1)) n)
    exact_mod_cast h
  have hmass : ∑ e ∈ p.support, ‖ψ (p.coeff e)‖ ≤ (S+1)^n * Real.exp S := by
    refine le_trans (b := ∑ _e ∈ p.support, Real.exp S) ?_ ?_
    · refine Finset.sum_le_sum fun e _ => ?_
      have h := hc (InfinitePlace.mk ψ) e
      rw [InfinitePlace.norm_embedding_eq] at h
      exact h
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos S).le
  have hx : ∀ i, ‖ψ (z i:F)‖ ≤ B := by
    intro i
    rw [map_intCast, Complex.norm_intCast]
    exact hz i
  refine (Q484.Criterion.wholeEvalBound ψ _ p hB hx le_rfl hmass).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hB hd

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.signedValue


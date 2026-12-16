import Q484.Readout.RadixAssembly
import Q484.Readout.GaussianDigit

namespace Q484.Criterion
open Q484.Readout

private def controlled (B ε : ℝ) (n : ℕ) (x y : ℂ) : Prop :=
  ‖x‖ ≤ B^n ∧ ‖y‖ ≤ B^n ∧ ‖x-y‖ ≤ (n : ℝ) * ε * B^n

private theorem controlled_mul {B ε : ℝ} {n m : ℕ} {x y u v : ℂ}
    (hx : controlled B ε n x y) (hu : controlled B ε m u v) :
    controlled B ε (n+m) (x*u) (y*v) := by
  unfold controlled at *
  rw [pow_add, norm_mul, norm_mul, Nat.cast_add]
  refine ⟨mul_le_mul hx.1 hu.1 (norm_nonneg _) ((norm_nonneg _).trans hx.1),
    mul_le_mul hx.2.1 hu.2.1 (norm_nonneg _) ((norm_nonneg _).trans hx.2.1), ?_⟩
  rw [show x*u-y*v = (x-y)*u+y*(u-v) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  exact (add_le_add
    (mul_le_mul hx.2.2 hu.1 (norm_nonneg _) ((norm_nonneg _).trans hx.2.2))
    (mul_le_mul hx.2.1 hu.2.2 (norm_nonneg _) ((norm_nonneg _).trans hx.2.1))).trans_eq
    (by ring)

private theorem controlled_monomial {σ : Type} (x y : σ → ℂ) (B ε : ℝ)
    (h : ∀ i, controlled B ε 1 (x i) (y i)) (e : σ →₀ ℕ) :
    controlled B ε (e.sum fun _ n => n)
      (e.prod fun i n => x i ^ n) (e.prod fun i n => y i ^ n) := by
  classical
  have hp (i : σ) (n : ℕ) : controlled B ε n (x i ^ n) (y i ^ n) := by
    induction n with
    | zero => simp [controlled]
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact controlled_mul ih (h i)
  unfold Finsupp.sum Finsupp.prod
  induction e.support using Finset.induction_on with
  | empty => simp [controlled]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact controlled_mul (hp i (e i)) ih

theorem polynomialSensitivity {σ : Type} (P : MvPolynomial σ ℤ) (d : ℕ)
    (x y : σ → ℂ) (B ε : ℝ) (hB : 1 ≤ B) (he : 0 ≤ ε)
    (hx : ∀ i, ‖x i‖ + ε ≤ B) (herr : ∀ i, ‖x i - y i‖ ≤ ε)
    (hd : P.totalDegree ≤ d) :
    ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) x P -
      MvPolynomial.eval₂ (Int.castRingHom ℂ) y P‖ ≤
      (∑ e ∈ P.support, ‖(P.coeff e : ℂ)‖) * ((d : ℝ) * ε * B^d) := by
  have h (i : σ) : controlled B ε 1 (x i) (y i) := by
    simp only [controlled, pow_one, Nat.cast_one, one_mul]
    refine ⟨by linarith [hx i], ?_, (herr i).trans (le_mul_of_one_le_right he hB)⟩
    have hh := norm_sub_le (x i) (x i - y i)
    rw [sub_sub_cancel] at hh
    linarith [hx i, herr i]
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun e he' => ?_
  rw [← mul_sub, norm_mul, Int.coe_castRingHom]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hn : e.sum (fun _ n => n) ≤ d :=
    le_trans (Finset.le_sup (f := fun a : σ →₀ ℕ => a.sum (fun _ n => n)) he') hd
  apply (controlled_monomial x y B ε h e).2.2.trans
  have hb : 0 ≤ B := zero_le_one.trans hB
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) he)
    (pow_le_pow_right₀ hB hn) (pow_nonneg hb _) (by positivity)

theorem networkSensitivity {σ J L : Type} [Fintype L] (t d r : ℕ)
    (u v : σ → Fin (2*r+1) → ℤ) (a : L → MvPolynomial σ ℤ)
    (T : L → J → MvPolynomial σ ℤ) (x : Fin t → J) (z : σ → ℂ)
    (B ε : ℝ) (hB : 1 ≤ B) (he : 0 ≤ ε) (hz : ∀ i, ‖z i‖ + ε ≤ B)
    (herr : ∀ i, ‖z i - (gaussianDigit r (u i) (v i)).eval 2 / 2^r‖ ≤ ε)
    (hd : (networkPower t a T x).totalDegree ≤ d) :
    let P := networkPower t a T x
    ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) z P -
      radixEval r (fun i => gaussianDigit r (u i) (v i)) 2 P‖ ≤
      (∑ e ∈ P.support, ‖(P.coeff e : ℂ)‖) * ((d : ℝ) * ε * B^d) := by
  exact polynomialSensitivity _ d z
    (fun i => (gaussianDigit r (u i) (v i)).eval 2 / 2^r) B ε hB he hz herr hd

end Q484.Criterion

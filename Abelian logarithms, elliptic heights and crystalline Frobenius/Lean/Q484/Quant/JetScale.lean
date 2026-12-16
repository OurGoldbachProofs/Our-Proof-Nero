import Q484.Quant.Input
import Q484.Quant.Condition

namespace Q484.Quant
open Filter Q484.Main Q484.Readout Q484.Tensor MvPolynomial Asymptotics

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
  {r u : ℕ} {E : ℝ} {z : ι → K}

/-- Use the exact stopping recurrence to verify the growth condition
for the modified precision. -/
theorem QuantitativeInput.scaled_jets (x : QuantitativeInput r u E z)
    (m D : ℕ → ℝ) (y : ℕ → ℕ → ℝ) {a A L : ℝ}
    (ha : 0 < a) (hA : 0 < A)
    (hm : Tendsto m atTop atTop)
    (hD : ∀ᶠ n in atTop, 1 ≤ D n ∧ D n ≤ m n)
    (hsize : ∀ᶠ n in atTop, Real.log (m n) ≤ L * y n (u - 1))
    (h0 : ∀ n, y n 0 = A * Real.log (coeffHeight (x.f n)))
    (hstep : ∀ n j, 1 ≤ j → j < u → y n j = (y n (j - 1)) ^
      (((1 + x.θ) * ((Fintype.card ι * r : ℕ) : ℝ) + x.ε) * ((u - j : ℕ) : ℝ))) :
    ∀ᶠ n in atTop, ∀ w : Fin (Fintype.card ι * r) → Letter ι,
      localPair 1 ((2 : ℝ) ^ (-30 * (m n * D n ^ ((1 + x.θ) * a))))
        (pureCoordinates _ (jetDirection ι K) w)
        (aeval z (jetTensor _ (fun i => (x.a n i : ℚ)) (jetDirection ι ℚ)
          (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) w)) := by
  let t := (1 + x.θ) * a
  let e := ((1 + x.θ) * ((Fintype.card ι * r : ℕ) : ℝ) + x.ε) ^ (u - 1) *
    ((u - 1).factorial : ℝ)
  have ht := mul_pos (add_pos zero_lt_one x.ht) ha
  have hP : ∀ᶠ n in atTop, m n ≤ m n * D n ^ t := by
    filter_upwards [hD] with n h
    exact le_mul_of_one_le_right (zero_le_one.trans (h.1.trans h.2))
      (Real.one_le_rpow h.1 ht.le)
  apply x.jets (fun n => m n * D n ^ t) (tendsto_atTop_mono' atTop hP hm)
  refine Asymptotics.IsBigO.of_bound ((1 + t) * L * A ^ e) ?_
  filter_upwards [hD,hsize,hP] with n hd hsize' hp
  have hm1 := hd.1.trans hd.2
  have hn := Real.log_nonneg (show 1 ≤ coeffHeight (x.f n) from
    le_trans (by norm_num : (1 : ℝ) ≤ 2) (coeffHeight_min _))
  have hy : y n (u - 1) = A ^ e * Real.log (coeffHeight (x.f n)) ^ e := by
    rw [recurrence_last (by rw [h0]; exact mul_nonneg hA.le hn) (hstep n), h0,
      Real.mul_rpow hA.le hn]
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (hm1.trans hp))]
  rw [abs_of_nonneg (Real.rpow_nonneg hn _)]
  rw [Real.log_mul (zero_lt_one.trans_le hm1).ne'
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hd.1) _).ne',
    Real.log_rpow (zero_lt_one.trans_le hd.1)]
  calc
    _ ≤ Real.log (m n) + t * Real.log (m n) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.log_le_log (zero_lt_one.trans_le hd.1) hd.2) ht.le)
    _ = (1+t) * Real.log (m n) := by ring
    _ ≤ (1+t) * (L * y n (u - 1)) := mul_le_mul_of_nonneg_left hsize'
      (add_nonneg zero_le_one ht.le)
    _ = _ := by rw [hy]; simp only [e, mul_assoc]

end Q484.Quant

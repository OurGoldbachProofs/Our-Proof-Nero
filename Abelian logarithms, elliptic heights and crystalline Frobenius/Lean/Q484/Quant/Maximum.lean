import Q484.Quant.Reduction

namespace Q484.Quant
open MvPolynomial

variable {ι M : Type} [Fintype ι] [NormedField M] [CharZero M] [IsUltrametricDist M]

theorem integral_of_maximum (z : ι → M) {r : ℕ} {E c : ℝ} (he : 0 ≤ E) (hc : 0 < c)
    (bound : ∀ f : MvPolynomial ι ℤ, f ≠ 0 → f.totalDegree ≤ r →
      ∀ H : ℝ, 2 ≤ H → (∃ m, |(f.coeff m : ℝ)| = H) →
      (∀ m, |(f.coeff m : ℝ)| ≤ H) →
      0 < ‖eval z (MvPolynomial.map (algebraMap ℤ M) f)‖ ∧
      -Real.log ‖eval z (MvPolynomial.map (algebraMap ℤ M) f)‖ ≤
        (2 : ℝ) ^ (c * Real.log H ^ E)) :
    IntegralMeasure z r E := by
  classical
  refine ⟨c * (2:ℝ)^E, by positivity, ?_⟩
  intro f hf hd X hX hcoeff
  have hs : f.support.Nonempty := by
    by_contra h
    apply hf
    ext m
    have hm : m ∉ f.support := fun hm => h ⟨m,hm⟩
    rw [mem_support_iff, not_not] at hm
    simpa using hm
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image f.support (fun m => |(f.coeff m : ℝ)|) hs
  have h1 : (1 : ℝ) ≤ |(f.coeff i : ℝ)| := by
    have ha := Int.natAbs_pos.mpr (mem_support_iff.mp hi)
    simpa using (Nat.cast_le (α := ℝ)).mpr (show 1 ≤ (f.coeff i).natAbs from ha)
  have h2 : 2 ≤ 2 * |(f.coeff i : ℝ)| := by linarith
  have hdouble (m : ι →₀ ℕ) : |((f+f).coeff m : ℝ)| = 2 * |(f.coeff m : ℝ)| := by
    change |((f.coeff m + f.coeff m : ℤ) : ℝ)| = _
    rw [Int.cast_add, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hne : f + f ≠ 0 := by
    intro h
    have hh := hdouble i
    rw [h] at hh
    change |((0 : ℤ) : ℝ)| = 2 * |(f.coeff i : ℝ)| at hh
    rw [Int.cast_zero, abs_zero] at hh
    linarith
  have hle (m : ι →₀ ℕ) : |((f+f).coeff m : ℝ)| ≤ 2 * |(f.coeff i : ℝ)| := by
    rw [hdouble]
    by_cases hm : m ∈ f.support
    · exact mul_le_mul_of_nonneg_left (hmax m hm) (by norm_num)
    rw [mem_support_iff, not_not] at hm
    rw [hm, Int.cast_zero, abs_zero, mul_zero]
    positivity
  obtain ⟨hp,hb⟩ := bound (f+f) hne ((totalDegree_add _ _).trans (max_le hd hd)) _ h2
    ⟨i,hdouble i⟩ hle
  simp only [map_add] at hp hb
  have hu (x : M) : ‖x+x‖ ≤ ‖x‖ := by
    simpa [dist_eq_norm_sub] using IsUltrametricDist.dist_triangle_max (x+x) x 0
  refine ⟨hp.trans_le (hu _), (neg_le_neg (Real.log_le_log hp (hu _))).trans (hb.trans ?_)⟩
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hX0 : 0 < X := by linarith
  have hlog : Real.log (2 * |(f.coeff i : ℝ)|) ≤ 2 * Real.log X := by
    rw [two_mul (Real.log X), ← Real.log_mul hX0.ne' hX0.ne']
    exact Real.log_le_log (by linarith) (mul_le_mul hX (hcoeff i) (abs_nonneg _) hX0.le)
  have hr := Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog he
  rw [Real.mul_rpow (by norm_num) (Real.log_nonneg (by linarith : 1 ≤ X))] at hr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hr hc.le

end Q484.Quant






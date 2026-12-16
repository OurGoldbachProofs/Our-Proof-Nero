import Mathlib

namespace Q484.JointCrystal
open PowerSeries Filter
noncomputable section

variable {K : Type*} [NormedField K]

def curveBoxTaylorSeries (P : PowerSeries K) (z : K) : PowerSeries K :=
  PowerSeries.mk fun n => ∑' k : ℕ, coeff (k+n) P * ((k+n).choose n : K) * z^k

theorem curveBoxTaylorSeries_coeff (P : PowerSeries K) (z : K) (n : ℕ) :
    coeff n (curveBoxTaylorSeries P z) =
      ∑' k : ℕ, coeff (k+n) P * ((k+n).choose n : K) * z^k := by
  rw [curveBoxTaylorSeries, coeff_mk]

variable [IsUltrametricDist K] {P : PowerSeries K} {z : K} {A B : ℝ}

theorem curveBoxTaylorSeries_term (hP : ∀ n, ‖coeff n P‖ ≤ A*B^n) (n k : ℕ) :
    ‖coeff (k+n) P * ((k+n).choose n : K) * z^k‖ ≤ A*B^n * (B*‖z‖)^k := by
  rw [norm_mul,norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K
      ((k+n).choose n))).trans (hP (k+n))) (pow_nonneg (norm_nonneg z) k)).trans ?_
  rw [mul_pow,pow_add]
  exact le_of_eq (by ring)

theorem curveBoxTaylorSeries_summable (hP : ∀ n, ‖coeff n P‖ ≤ A*B^n)
    (hB : 0 ≤ B) (hz : B*‖z‖ < 1) (n : ℕ) :
    Summable (fun k : ℕ => ‖coeff (k+n) P * ((k+n).choose n : K) * z^k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (curveBoxTaylorSeries_term hP n)
    ((summable_geometric_of_lt_one (mul_nonneg hB (norm_nonneg z)) hz).mul_left (A*B^n))

theorem curveBoxTaylorSeries_bound [CompleteSpace K] (hP : ∀ n, ‖coeff n P‖ ≤ A*B^n)
    (hB : 0 ≤ B) (hz : B*‖z‖ < 1) (n : ℕ) :
    ‖coeff n (curveBoxTaylorSeries P z)‖ ≤ A*B^n := by
  rw [curveBoxTaylorSeries_coeff]
  have ha := (norm_nonneg _).trans (hP n)
  apply le_of_tendsto (curveBoxTaylorSeries_summable hP hB hz n).of_norm.hasSum.norm
  filter_upwards with s
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha
  intro k _
  exact (curveBoxTaylorSeries_term hP n k).trans
    (mul_le_of_le_one_right ha (pow_le_one₀ (mul_nonneg hB (norm_nonneg z)) hz.le))

end
end Q484.JointCrystal

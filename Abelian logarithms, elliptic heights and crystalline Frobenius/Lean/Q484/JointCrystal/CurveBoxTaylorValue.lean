import Q484.JointCrystal.CurveBoxTaylorBound
import Q484.HeightGrid.HValue

namespace Q484.JointCrystal
open PowerSeries Q484.HeightGrid Finset

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

private theorem curveBoxTaylorDegrees (F : ℕ × ℕ → K) (h : Summable F) :
    (∑' p, F p) = ∑' n : ℕ, ∑ p ∈ antidiagonal n, F p := by
  let e : (Σ n : ℕ, ↥(antidiagonal n)) ≃ ℕ × ℕ :=
    HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hs : Summable (fun x => F (e x)) := e.summable_iff.mpr h
  rw [← e.tsum_eq F, hs.tsum_sigma]
  apply tsum_congr
  intro n
  conv_rhs => rw [← Finset.sum_finset_coe]
  rw [tsum_fintype] <;> rfl

theorem curveBoxTaylorValue {P : PowerSeries K} {z q : K} {A B : ℝ}
    (hP : ∀ n, ‖coeff n P‖ ≤ A*B^n) (hB : 0 ≤ B)
    (hz : B * ‖z‖ < 1) (hq : B * ‖q‖ < 1) :
    hValue (curveBoxTaylorSeries P z) q = hValue P (z+q) := by
  let F : ℕ × ℕ → K := fun x =>
    coeff (x.2+x.1) P * ((x.2+x.1).choose x.1 : K) * z^x.2 * q^x.1
  have hf : Summable F := by
    have ax := mul_nonneg hB (norm_nonneg q)
    have ay := mul_nonneg hB (norm_nonneg z)
    have h := (summable_geometric_of_lt_one ax hq).mul_of_nonneg
      (summable_geometric_of_lt_one ay hz) (fun n => pow_nonneg ax n) (fun n => pow_nonneg ay n)
    apply Summable.of_norm_bounded (h.mul_left A)
    rintro ⟨i,j⟩
    change ‖coeff (j+i) P * ((j+i).choose i : K) * z^j * q^i‖ ≤
      A * ((B*‖q‖)^i * (B*‖z‖)^j)
    rw [norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_right (curveBoxTaylorSeries_term (z := z) hP i j)
      (pow_nonneg (norm_nonneg q) i)).trans ?_
    rw [mul_pow B ‖q‖]
    exact le_of_eq (by ring)
  unfold hValue
  trans ∑' p, F p
  · rw [hf.tsum_prod]
    apply tsum_congr
    intro n
    rw [curveBoxTaylorSeries_coeff,← tsum_mul_right]
  rw [curveBoxTaylorDegrees F hf]
  apply tsum_congr
  intro n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F (i,j)),
    add_comm z q,add_pow,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [F,Nat.sub_add_cancel h]
  ring

end Q484.JointCrystal


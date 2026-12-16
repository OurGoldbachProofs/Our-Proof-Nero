import Mathlib

namespace Q473Plus.Exact
open Filter Topology Finset
variable {K A : Type*} [NontriviallyNormedField K] [NormedRing A]
    [NormedAlgebra K A] [CompleteSpace A]

noncomputable def coefficientSeries (K : Type*) [NontriviallyNormedField K]
    [NormedAlgebra K A] (f : ℕ → A) : FormalMultilinearSeries K K A :=
  fun n => ContinuousMultilinearMap.mkPiRing K (Fin n) (f n)

theorem coefficientSeries_coeff (f : ℕ → A) (n : ℕ) :
    (coefficientSeries K f).coeff n = f n := by
  change ContinuousMultilinearMap.mkPiRing K (Fin n) (f n) 1 = f n
  simp

theorem lineAbsolute {f : K → A} {P : FormalMultilinearSeries K K A}
    (hp : HasFPowerSeriesAt f P 0) :
    ∀ᶠ t in 𝓝 (0 : K), Summable fun n => ‖t^n • P.coeff n‖ := by
  obtain ⟨r,h⟩ := hp
  filter_upwards [Metric.eball_mem_nhds (0 : K) (h.r_pos.trans_le h.r_le)] with t ht
  simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff] using P.summable_norm_apply ht

theorem cauchyLine {f g : K → A} {P Q : FormalMultilinearSeries K K A}
    (hp : HasFPowerSeriesAt f P 0) (hq : HasFPowerSeriesAt g Q 0) :
    HasFPowerSeriesAt (fun t => f t * g t)
      (coefficientSeries K fun n => ∑ ij ∈ antidiagonal n, P.coeff ij.1 * Q.coeff ij.2) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [hasFPowerSeriesAt_iff.mp hp,hasFPowerSeriesAt_iff.mp hq,
    lineAbsolute hp,lineAbsolute hq] with t hf hg af ag
  let u := fun n : ℕ => t^n • P.coeff n
  let v := fun n : ℕ => t^n • Q.coeff n
  have hs : HasSum (fun n => ∑ ij ∈ antidiagonal n, u ij.1 * v ij.2)
      (f (0+t) * g (0+t)) := by
    rw [← hf.tsum_eq,← hg.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm af ag]
    exact (summable_sum_mul_antidiagonal_of_summable_norm' af hf.summable ag hg.summable).hasSum
  convert hs using 1
  funext n
  rw [coefficientSeries_coeff,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  simp only [u,v,smul_mul_assoc,mul_smul_comm,← mul_smul,← pow_add,
    Nat.add_comm ij.2 ij.1,Finset.HasAntidiagonal.mem_antidiagonal.mp hij]

end Q473Plus.Exact

import Q473Plus.Exact.CauchyLine
import Q473Plus.Exact.ExpFormal

namespace Q473Plus.Exact
open Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

noncomputable def monomialSeries (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] A]
    (k : ℕ) (a : A) := coefficientSeries ℚ_[p] (fun n => if n = k then a else 0)

theorem monomialHasSeries (k : ℕ) (a : A) :
    HasFPowerSeriesAt (fun t : ℚ_[p] => t^k • a) (monomialSeries p k a) 0 := by
  rw [hasFPowerSeriesAt_iff]
  refine Eventually.of_forall fun t => ?_
  rw [zero_add]
  have h : (fun n : ℕ => t^n • (monomialSeries p k a).coeff n) =
      (fun n : ℕ => if n = k then t^k • a else 0) := by
    funext n
    by_cases hn : n = k <;> simp [monomialSeries,coefficientSeries_coeff,hn]
  rw [h]
  exact hasSum_ite_eq k _

theorem recoverFormal (hr : 0 < (expSeries ℚ_[p] A).radius)
    (f low : ℚ_[p] → A) (hf : f 0 = 1)
    (P Q L : FormalMultilinearSeries ℚ_[p] ℚ_[p] A)
    (hp : HasFPowerSeriesAt f P 0)
    (hq : HasFPowerSeriesAt (fun t => matrixLog hr (f t) - low t) Q 0)
    (hL : HasFPowerSeriesAt low L 0) :
    (Q+L).coeff 0 = 0 ∧ (expSeries ℚ_[p] A).comp (Q+L) = P := by
  have hs : HasFPowerSeriesAt (fun t => matrixLog hr (f t)) (Q+L) 0 := by
    apply (hq.add hL).congr
    exact Eventually.of_forall fun t => sub_add_cancel _ _
  constructor
  · have hz := (hasFPowerSeriesAt_iff.mp hs).self_of_nhds
    have eq : (fun n : ℕ => (0 : ℚ_[p])^n • (Q+L).coeff n) =
        (fun n : ℕ => if n = 0 then (Q+L).coeff 0 else 0) := by
      funext n
      by_cases hn : n = 0 <;> simp [hn,zero_pow]
    rw [eq,zero_add,hf,matrixLog_one] at hz
    exact (hasSum_ite_eq 0 _).unique hz
  · exact inverseExpFormal hr f hf P (Q+L) hp hs

end Q473Plus.Exact

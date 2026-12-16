import Q473Plus.Exact.AnalyticProducts

namespace Q473Plus.Exact
open NormedSpace Q473Plus.Cad Filter Topology
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

theorem matrixRemainder (hr : 0 < (expSeries ℚ_[p] A).radius) :
    ∃ F G : FormalMultilinearSeries ℚ_[p] (A × A) A, ∀ᶠ z in 𝓝 (0 : A × A),
      HasSum (fun n => F n fun _ => z) (matrixLog hr (exp z.1 * exp z.2) -
        (z.1 + z.2 + (2 : ℚ_[p])⁻¹ • (z.1*z.2-z.2*z.1))) ∧
      HasSum (fun n => G n fun _ => z)
        (matrixLog hr (exp z.1 * exp z.2 * exp (-z.1) * exp (-z.2)) - (z.1*z.2-z.2*z.1)) := by
  have a : AnalyticAt ℚ_[p] (fun z : A × A => z.1) 0 := analyticAt_fst
  have b : AnalyticAt ℚ_[p] (fun z : A × A => z.2) 0 := analyticAt_snd
  have br : AnalyticAt ℚ_[p] (fun z : A × A => z.1*z.2-z.2*z.1) 0 :=
    (a.mul b).sub (b.mul a)
  have half : AnalyticAt ℚ_[p] (fun _ : A × A => (2 : ℚ_[p])⁻¹) 0 := analyticAt_const
  exact analyticRemainders hr (fun z => z.1 + z.2 + (2 : ℚ_[p])⁻¹ • (z.1*z.2-z.2*z.1))
    (fun z => z.1*z.2-z.2*z.1) ((a.add b).add (half.smul br)) br

end Q473Plus.Exact

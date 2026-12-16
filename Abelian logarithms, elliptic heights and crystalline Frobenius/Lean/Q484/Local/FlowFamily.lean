import Q484.Local.PointFlow
import Q484.Local.FlowBall

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Local
attribute [local instance] chartAlgebra

theorem regularFlowFamily (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K]
    {ρ : Type*} [Fintype ρ] {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (hU : IsAffineOpen C.U)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (w : ρ → ℝ) (hw : ∀ i, 0 < w i)
    (gen : ∀ f : Γ(A.left, C.U), ∃ P : MvPolynomial ρ K, MvPolynomial.aeval C.coord P = f)
    (D : Γ(A.left, C.U) →+ Γ(A.left, C.U))
    (constants : ∀ a : K, D (chartConstants C a) = 0)
    (leib : ∀ a b, D (a * b) = D a * b + a * D b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : fieldSource K ⟶ A) (ht : pointSupport A t ∈ C.U),
      (∀ i, ‖C.evalK t ht i‖ ≤ w i) →
      ∃ a : K → {u : fieldSource K ⟶ A // pointSupport A u ∈ C.U},
        a 0 = ⟨t, ht⟩ ∧
        (∀ z : K, ‖z‖ < δ →
          (∀ i, ‖C.evalK (a z).val (a z).property i‖ ≤ w i) ∧
          (∀ f, chartEvaluation C (a z).val (a z).property f =
            ∑' n : ℕ, chartEvaluation C t ht (D^[n] f) * (n.factorial : K)⁻¹ * z ^ n) ∧
          ∀ x : K, ‖x‖ < δ → ∀ f,
            (∑' n : ℕ, chartEvaluation C (a z).val (a z).property (D^[n] f) *
              (n.factorial : K)⁻¹ * x ^ n) =
            ∑' n : ℕ, chartEvaluation C t ht (D^[n] f) *
              (n.factorial : K)⁻¹ * (x+z) ^ n) ∧
        ∀ f, HasFPowerSeriesOnBall (fun z => chartEvaluation C (a z).val (a z).property f)
          (FormalMultilinearSeries.ofScalars K (fun n : ℕ =>
            chartEvaluation C t ht (D^[n] f) * (n.factorial : K)⁻¹))
          0 (ENNReal.ofReal δ) := by
  classical
  obtain ⟨r, hr, flow⟩ := regularPointFlow p C hU ultra w hw gen D constants leib
  obtain ⟨s, hs, bounds⟩ := regularChartRadius C p ultra w hw gen D constants leib
  let δ := min r s
  have hd : 0 < δ := lt_min hr hs
  refine ⟨δ, hd, fun t ht hb => ?_⟩
  have pts := fun (z : K) (hz : ‖z‖ < δ) =>
    (flow t ht hb z (hz.trans_le (min_le_left _ _))).exists
  let a : K → {u : fieldSource K ⟶ A // pointSupport A u ∈ C.U} :=
    fun z => if hz : ‖z‖ < δ then (pts z hz).choose else ⟨t, ht⟩
  have eq (z : K) (hz : ‖z‖ < δ) : a z = (pts z hz).choose := dite_eq_left hz
  refine ⟨a, ?_, ?_, ?_⟩
  · have hz : ‖(0 : K)‖ < δ := by simpa using hd
    rw [eq 0 hz]
    apply chartEvaluation_injective C hU
    apply AlgHom.ext
    intro f
    refine ((pts 0 hz).choose_spec.2.1 f).trans ?_
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      rw [zero_pow hn, mul_zero]
  · intro z hz
    rw [eq z hz]
    have h := (pts z hz).choose_spec
    exact ⟨h.1, h.2.1, fun x hx => h.2.2 x (hx.trans_le (min_le_left _ _))⟩
  · intro f
    obtain ⟨M, H⟩ := bounds f
    have h := H t ht hb 0 (by simpa using hs)
    have g := flowBall (fun n => chartEvaluation C t ht (D^[n] f) *
      (n.factorial : K)⁻¹) (M := M) hd (fun n =>
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (min_le_right r s) n)
          (norm_nonneg _)).trans (h.2 n))
    refine ⟨g.r_le, g.r_pos, ?_⟩
    intro z hz
    have hz' : ‖z‖ < δ := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right] at hz
      exact (ENNReal.ofReal_lt_ofReal_iff hd).mp hz
    erw [zero_add, eq z hz', (pts z hz').choose_spec.2.1 f]
    simpa only [zero_add] using g.hasSum hz

end Q484.Local

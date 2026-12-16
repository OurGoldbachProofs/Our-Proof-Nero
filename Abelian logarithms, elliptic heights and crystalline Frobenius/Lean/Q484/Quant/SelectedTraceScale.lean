import Q484.Quant.ChangedNode
import Q484.Quant.PaperTrace

namespace Q484.Quant
open Q484.Criterion Q484.Scales Q484.MovingCompare Q484.Spectral Filter Real

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem selected_trace_scale {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a θ : ℝ} (ha : 0 < a) (ht : 0 < θ) (ht' : θ < 1) (C : ℝ)
    (p q e E L w : ℕ) {b c d : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hd : b+c+3 < d) :
    let α := θ*a/2
    ∀ᶠ i in atTop,
      ChangedNumbers (auxU k (m i)) ((auxU k (m i))^100)
        (m i) (D i) a α ((m i:ℝ) * smoothR (m i)^C) ∧
      precision ((a+α)/2) (m i) (D i) = precision ((1+θ/2)*a/2) (m i) (D i) ∧
      let U := (auxU k (m i) : ℝ)
      let γ := (sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2
      let ε := (U^100)⁻¹
      let copies := (auxU k (m i))^100
      let P := precision ((a+α)/2) (m i) (D i)
      let tol := (2 : ℝ)^(-(U^350))
      (∀ (n r deg trunc bits width : ℕ) (T : Type) [Fintype T] [Nonempty T] (diam delta ideal : ℝ),
        (n : ℝ) ≤ U → r ≤ m i ^ p → deg ≤ m i ^ q → Fintype.card T ≤ m i ^ e →
        0 ≤ diam → diam ≤ 2 → delta ≤ U →
        (trunc : ℝ) ≤ (m i : ℝ) * smoothR (m i)^C → 0 < width →
        3 * (bits : ℝ) + 2 * (log width / log 2) ≤ 2 * U → 0 ≤ ideal → ideal ≤ U →
        DiscTolerance trunc (upperQ α (m i) (D i)) bits width copies ideal diam tol (4 * U^102) ∧
        0 ≤ γ ∧ ε + (1 + 2 * γ) * ε + 4 * γ * (U^3)⁻¹ * n ≤ γ / 2 ∧
        diam * (log (Fintype.card (PairedIndex r deg T)) / log 2) ≤ U^2 ∧
        1 + delta * (log 3 / log 2) + U^2 < (copies : ℝ) * γ / 2) ∧
      (∀ (ι V : Type) [Fintype ι] [DecidableEq ι] (places : Finset V) (N : ℕ),
        places.card ≤ m i ^ E → N ≤ m i ^ L → Fintype.card ι ≤ w →
        ∀ x z : ℝ, x ≤ (2:ℝ) ^ (-(U^380)) → z ≤ (2:ℝ) ^ (-(U^380)) →
        x + (∑ _v ∈ places, ∑ _i : ι → Fin N, discTraceError P (smoothR (m i)) b c d) +
          z ≤ tol) := by
  intro α
  have hα : 0 < α := by unfold α; positivity
  have hs : α ≤ a := by unfold α; nlinarith [mul_lt_mul_of_pos_right ht' ha]
  have he : (a+α)/2 = (1+θ/2)*a/2 := by unfold α; ring
  filter_upwards [changed_numbers h hk hα hs C,
    paper_trace_budget h hk (show 0 < (a+α)/2 by positivity) hα C p q e E L w hb hc hd]
    with i hn hp
  exact ⟨hn,congrArg (fun s => precision s (m i) (D i)) he,hp⟩

end Q484.Quant

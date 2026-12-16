import Q484.FourierCut.JetScale
import Q484.FourierCut.Polynomial

namespace Q484.FourierCut
open Filter Q484.Scales

theorem jet_polynomial_truncation {F σ : Type*} [Field F]
    {m D : ℕ → ℕ} (h : PaperScale m D)
    {a s T c : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hT : 0 ≤ T) (hc : 0 ≤ c)
    {l : ℕ} (hk : 2 ≤ l) (d e k : ℕ) :
    ∀ᶠ i in atTop,
      let x := smoothR (m i)
      let P := precision a (m i) (D i)
      let q := ⌈P * x ^ (s + T + (k : ℝ) + 70)⌉₊
      let L := ⌈P * x ^ (s + T + (k : ℝ) + 70 + c + 1)⌉₊
      ∀ (H J n : ℕ) (K η ρ δ W : ℝ) (Ω : Set (Fin d → ℝ))
        (τ : F →+* ℂ) (p : MvPolynomial σ F) (z : (Fin d → ℂ) → σ → ℂ)
        (v : Fin d → Fin d → ℂ),
        (H : ℝ) ≤ P * x ^ s → J ≤ m i * ⌈x⌉₊ ^ (k+65) →
        1 ≤ K → K ≤ (m i : ℝ) ^ e → (x ^ c)⁻¹ ≤ η → (x ^ c)⁻¹ ≤ ρ →
        p.totalDegree ≤ n → 1 ≤ W → generatorBalls z Ω η ρ W →
        (∑ j ∈ p.support, ‖τ (p.coeff j)‖) * W ^ n ≤ (2 : ℝ) ^ H →
        0 < δ → (∀ y ∈ Ω, ∀ j, δ ≤ y j ∧ y j ≤ 1 - δ) →
        2 * Real.pi ≤ K → (∀ j, (∑ r, ‖v j r‖) * (2 * Real.pi) ≤ K) →
        0 < L ∧ 0 < ⌊x⌋₊ ∧ L * ⌊x⌋₊ ^ 40 ≤ m i ^ l ∧ L ≤ m i ^ 2 ∧
        retainedJets Ω η L H q J v (conjugatePolynomial τ p z) := by
  filter_upwards [jet_chart_scale h ha hs hT hc hk d e k] with i hi
  intro x P q L H J n K η ρ δ W Ω τ p z v hh hj hK hu hη hρ hn hw hz hm hδ hΩ hπ hv
  obtain ⟨hl, hr, hgrid, hsq, hcut, cost, hb, hd⟩ :=
    hi H J K η ρ hh hj hK hu hη hρ
  have hx : 0 < x := smoothR_pos _
  have hp : 0 < (x ^ c)⁻¹ := by positivity
  exact ⟨hl, hr, hgrid, hsq, polynomial_truncation τ p z hn hw hz hm
    (hp.trans_le hη) (hp.trans_le hρ) hδ hΩ hl hK hcut cost hb hd v hπ hv⟩

end Q484.FourierCut


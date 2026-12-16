import Q484.Readout.IntegralGridRows
import Q484.Readout.ChartSeriesBound
import Q484.Readout.IntegralSeries

namespace Q484.Readout
open MvPolynomial
open scoped NumberField

set_option maxHeartbeats 1600000 in
theorem rowSeriesCost {σ F X : Type} [Fintype σ] [Field F] [NumberField F] {d : ℕ}
    (I H : X → Ideal (𝓞 F)) (J : ℕ) (r W : X → (F →+* ℂ) → ℝ)
    (z : X → (F →+* ℂ) → (Fin d → ℂ) → σ → ℂ)
    (hz : ∀ x u, IntegralSeries (fun t : RowTests F d => t.1)
      (fun t l => (r x t.1 : ℂ) * t.2.val l) (I x) (H x) J 1
      (fun t => z x t.1 t.2.val u))
    (hW : ∀ x ψ, 1 ≤ W x ψ) (hr : ∀ x ψ, 0 < r x ψ) (hr' : ∀ x ψ, r x ψ ≤ 1)
    (hb : ∀ x ψ v, (∀ l, ‖v l‖ = 1) → ∀ u, ‖z x ψ v u‖ ≤ W x ψ) :
    ∃ G : X → (σ →₀ ℕ) → (Fin d → ℕ) → F,
      (∀ x (q : MvPolynomial σ F) (ψ : F →+* ℂ) (v : Fin d → ℂ), (∀ l, ‖v l‖ = 1) →
        HasSum (fun k => ψ (∑ j ∈ q.support, q.coeff j * G x j k) *
          (r x ψ : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
          (eval (z x ψ v) (MvPolynomial.map ψ q))) ∧
      (∀ x (j : σ →₀ ℕ), JetClears (I x) (H x) (∑ i ∈ j.support, j i) J (G x j)) ∧
      ∀ x (ψ : F →+* ℂ) (D : ℕ) (j : σ →₀ ℕ), (∑ i ∈ j.support, j i) ≤ D →
        ∀ k : Fin d → ℕ, (∑ i, k i) ≤ J → ‖ψ (G x j k)‖ ≤ W x ψ ^ D / r x ψ ^ J := by
  choose G hden hmono hG using fun x =>
    integralSeries_radius (fun t : RowTests F d => t.1) (fun t => t.2.val)
      (I x) (H x) J (fun t => z x t.1 t.2.val) (fun t => (r x t.1 : ℂ)) (hz x)
  refine ⟨G, ?_, hden, ?_⟩
  · exact fun x q ψ v hv => hG x q (ψ, ⟨v,hv⟩)
  · intro x ψ D j hj k hk
    exact chartSeries_bound ψ (G x) (z x ψ) (hW x ψ) (hr x ψ) (hr' x ψ)
      (hb x ψ) j hj (fun v hv => hmono x j (ψ, ⟨v,hv⟩)) k hk

end Q484.Readout


import Q484.JointCrystal.CurveBoxHolomorphic
import Q484.Readout.GridCircleJet
import Q484.Readout.RowOrbitBound

namespace Q484.JointCrystal
open Q484.FourierCut Q484.Readout Q484.Arch Q484.Smooth Q484.Main
open scoped Classical
set_option maxHeartbeats 1800000

theorem curveBoxPolynomial {σ K X Y : Type} [Field K] [DecidableEq X]
    {d : ℕ} {S : Finset (Fin d → ℕ)} {e : Y ≃ X × ↥S}
    {im : K} {bits deg : ℕ} {rad : X → (K →+* ℂ) → ℝ}
    {chart : X → (K →+* ℂ) → (Fin d → ℂ) → σ → ℂ}
    {Z : Matrix Y Y K} {B r H η radius W : ℝ}
    (hp : jetPresentationBound S e 1 im bits deg rad chart Z
      (B * Real.exp r + 2 / (2:ℝ)^bits))
    (hB : 0 ≤ B) (hr : r ≤ H)
    (ψ : K →+* ℂ) (v : Fin d → Fin d → ℂ) (point : X → Fin d → ℝ)
    (keep : X → Prop) {Ω : Set (Fin d → ℝ)} {z : (Fin d → ℂ) → σ → ℂ}
    (hη : 0 < η) (hW : 1 ≤ W) (hballs : generatorBalls z Ω η radius W)
    (hc : ∀ y, keep y → 3 * η ≤ Metric.infDist (point y) Ωᶜ →
      0 < rad y ψ ∧ (∃ R : ℝ, rad y ψ < R ∧ R * (∑ j, ‖v j‖) ≤ radius) ∧
      ∀ w : Fin d → ℂ, (∀ j, ‖w j‖ = 1) →
        chart y ψ w = z ((fun j => (point y j : ℂ)) + ∑ j, ((rad y ψ : ℂ) * w j) • v j))
    (J : ℕ) :
    ∃ (p : MvPolynomial σ K) (coeff : X → (Fin d → ℕ) → K),
      Z = shiftedJet S e 1 coeff ∧ p.totalDegree ≤ deg ∧
      (∀ (τ : K →+* ℂ) j, ‖τ (p.coeff j)‖ ≤ B * Real.exp H + 2) ∧
      ∀ y, keep y → 3 * η ≤ Metric.infDist (point y) Ωᶜ →
        ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
          ψ (coeff y i) = holoMultiDeriv v i (conjugatePolynomial ψ p z)
            (fun j => (point y j : ℂ)) / ∏ j, ((i j).factorial : ℂ) := by
  obtain ⟨a,p,he,hd,hcoeff,_,hs⟩ := hp
  refine ⟨p,a,he,hd,?_,?_⟩
  · intro τ j
    exact (hcoeff τ j).trans (add_le_add
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr) hB)
      (div_le_self (by norm_num) (one_le_pow₀ (by norm_num))))
  intro y hy hdist i _
  obtain ⟨hpos,⟨R,hR,hv⟩,hz⟩ := hc y hy hdist
  symm
  refine generator_circle ψ p z v hballs (point y) (by linarith) hW hpos hR
    (circle_direction_bound v hv) (fun k => ψ (a y k)) ?_ i
  intro w hw
  have h := hs y ψ w hw
  rw [hz w hw] at h
  exact h

end Q484.JointCrystal

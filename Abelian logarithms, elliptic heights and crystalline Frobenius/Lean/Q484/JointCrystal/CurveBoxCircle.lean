import Q484.JointCrystal.CurveBoxPolynomial
import Q484.Readout.TransferCircle

namespace Q484.JointCrystal
open Q484.FourierCut Q484.Readout Q484.Arch Q484.Smooth Q484.Main
open scoped Classical NumberField
set_option maxHeartbeats 2500000

open MvPolynomial in
theorem curveBoxCircle {F σ : Type} [Field F] [NumberField F] {d : ℕ}
    (ψ : F →+* ℂ) (b : σ → (Fin d → ℕ) → F)
    (q : MvPolynomial σ F) (a : (Fin d → ℕ) → F) (r : ℝ) (hr : 0 < r)
    (z : (Fin d → ℂ) → σ → ℂ)
    (hs : ∀ w, (∀ j, ‖w j‖ = 1) → ∀ u,
      HasSum (fun k => ψ (b u k) * ∏ l, ((r : ℂ) * w l) ^ k l) (z w u))
    (ha : ∀ w, (∀ j, ‖w j‖ = 1) →
      HasSum (fun k => ψ (a k) * (r : ℂ) ^ (∑ j, k j) * ∏ j, w j ^ k j)
        (eval (z w) (MvPolynomial.map ψ q)))
    (s : ℝ) (v : Fin d → ℂ) (y : σ → ℂ)
    (hb : ∀ u, HasSum (fun k => ψ (b u k) * ∏ l, ((s : ℂ) * v l) ^ k l) (y u)) :
    HasSum (fun k => ψ (a k) * (s : ℂ) ^ (∑ j, k j) * ∏ j, v j ^ k j)
      (eval y (MvPolynomial.map ψ q)) := by
  let T := Option { w : Fin d → ℂ // ∀ j, ‖w j‖ = 1 }
  let R : T → ℂ := fun t => t.elim (s : ℂ) (fun _ => (r : ℂ))
  let W : T → Fin d → ℂ := fun t => t.elim v (fun w => w.val)
  let Z : T → σ → ℂ := fun t => t.elim y (fun w => z w.val)
  have clear (c : F) : IdealClears (⊥ : Ideal (𝓞 F)) c := by
    intro l hl
    have he : l = 0 := hl
    exact ⟨0, by simp [he]⟩
  have hj (u) : JetClears (⊥ : Ideal (𝓞 F)) ⊥ 1 0 (b u) := by
    intro k _
    rw [pow_one]
    exact (clear (b u k)).restrict (Ideal.mul_le_left.trans Ideal.mul_le_left)
  have h : ∀ u, IntegralSeries (fun _ : T => ψ) (fun t l => R t * W t l) ⊥ ⊥ 0 1
      (fun t => Z t u) := by
    intro u
    refine ⟨b u, hj u, ?_⟩
    rintro (_ | w)
    · exact hb u
    · exact hs w.val w.property u
  obtain ⟨G,_,_,hG⟩ := integralSeries_radius (fun _ : T => ψ) W ⊥ ⊥ 0 Z R h
  have he := series_unique_field ψ hr a (fun k => ∑ j ∈ q.support, q.coeff j * G j k)
    (fun w => eval (z w) (MvPolynomial.map ψ q)) ha
    (fun w hw => hG q (some ⟨w,hw⟩))
  rw [funext he]
  exact hG q none

theorem curveBoxPolynomialLocal {σ K X Y : Type} [Field K] [NumberField K] [DecidableEq X]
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
    (hρ : 0 < radius)
    (hc : ∀ y, keep y → 3 * η ≤ Metric.infDist (point y) Ωᶜ →
      0 < rad y ψ ∧ ∃ (b : σ → (Fin d → ℕ) → K) (δ : ℝ), 0 < δ ∧
        (∀ w : Fin d → ℂ, (∀ j, ‖w j‖ = 1) → ∀ u,
          HasSum (fun k => ψ (b u k) * ∏ l, ((rad y ψ : ℂ) * w l) ^ k l) (chart y ψ w u)) ∧
        ∀ t : Fin d → ℂ, ‖t‖ < δ → ∀ u,
          HasSum (fun k => ψ (b u k) * ∏ l, t l ^ k l)
            (z ((fun j => (point y j : ℂ)) + ∑ j, t j • v j) u))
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
  obtain ⟨hpos,b,δ,hδ,hu,ht⟩ := hc y hy hdist
  let V := ∑ j, ‖v j‖
  have hv : 0 ≤ V := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let R := radius / (V + 1)
  have hR : 0 < R := by unfold R; positivity
  have hrv : R * V ≤ radius :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : V ≤ V + 1) hR.le).trans_eq
      (div_mul_cancel₀ radius (by positivity : 0 < V + 1).ne')
  obtain ⟨s,hs₀,hsmall⟩ := exists_between (lt_min hR hδ)
  symm
  refine generator_circle ψ p z v hballs (point y) (by linarith) hW hs₀ (lt_min_iff.mp hsmall).1
    (circle_direction_bound v hrv) (fun k => ψ (a y k)) ?_ i
  intro w hw
  have hw' : ‖fun l => (s : ℂ) * w l‖ < δ := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hs₀.le).mpr ?_) (lt_min_iff.mp hsmall).2
    intro l
    simp [norm_mul, hw, abs_of_pos hs₀]
  exact curveBoxCircle ψ b p (a y) _ hpos _ hu (hs y ψ) s w _ (ht _ hw')

end Q484.JointCrystal

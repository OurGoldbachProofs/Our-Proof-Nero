import Q484.PositiveSection.FWPolynomial
import Q484.PositiveSection.ProductChart

open Filter MvPolynomial
namespace Q484.PositiveSection
open Q484.Projection

variable {K B I σ ι : Type} [Field K] [Algebra K ℂ] [CommRing B] [Algebra K B]
    [Fintype I] {z : I → B} {t : σ → B} {w : ι → B} {δ : B}
    {D d g n : ℕ} {P Q : ℝ} {f : (Fin n → ℤ) → (B →ₐ[K] ℂ) → ℂ}

theorem section19.product (hs : section19 g z f) (hg : growth19 z f)
    (hbound : BoundAt K z t w δ D d P Q) :
    ∃ (c a₀ : ℕ) (C₀ : ℝ), 0 ≤ C₀ ∧ ∀ᶠ b : ℕ in atTop, ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop →
    Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
    ∀ {J ρ X : Type} [Fintype J] (index : J → (σ ⊕ ι ⊕ Unit) → ρ)
      (m : J → Fin n → ℤ) (L : ℝ), 1 ≤ L → (∀ a k, ‖(m a k : ℂ)‖ ≤ L) →
    let eta := (R j ^ b)⁻¹
    let H := C * (M j : ℝ)^g * Real.exp (C * L * (eta ^ c)⁻¹)
    let ε := H * eta⁻¹ * (1/2 : ℝ)^(M j)
    let T := Real.exp (C₀ * L * (eta ^ a₀)⁻¹) + ε
    ∀ (u : X → ρ → ℂ) (φ : J → X → B →ₐ[K] ℂ) (good : X → Prop),
      (∀ a x, good x → φ a x δ ≠ 0 ∧ 4 * eta ≤ ‖frame z (φ a x)‖ ∧
        u x ∘ index a = Sum.elim (fun k => φ a x (t k))
          (Sum.elim (fun k => φ a x (w k)) (fun _ => (φ a x δ)⁻¹)) ) →
      ∃ p : MvPolynomial ρ ℂ,
        p.totalDegree ≤ Fintype.card J * (D + d * (M j + 1) + 1 + 1) ∧
        (∀ v, (∀ k, ‖v k‖ = 1) →
          ‖eval v p‖ ≤ (P * (H * (1 + eta⁻¹) * Q^(M j))) ^ Fintype.card J) ∧
        ∀ x, good x → ‖eval (u x) p - ∏ a, f (m a) (φ a x)‖ ≤
          ((Fintype.card J : ℝ) * (H * eta⁻¹) * T ^ Fintype.card J) * (1/2 : ℝ)^(M j) := by
  obtain ⟨c, hc⟩ := hs.polynomial hbound
  obtain ⟨a₀,C₀,hC₀,hg⟩ := hg
  refine ⟨c,a₀,C₀,hC₀,?_⟩
  filter_upwards [hc] with b hb
  intro R M hR hM
  obtain ⟨C,hC,hj⟩ := hb R M hR hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hj,hR.eventually (eventually_gt_atTop 0)] with j hj' hr
  intro J ρ X _ index m L hL hm eta H ε T u φ good hu
  have hRj : 0 < R j := hr
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have he : 0 ≤ ε := by unfold ε H eta; positivity
  have hη : 0 < eta := by unfold eta; positivity
  have hT : 1 ≤ T := (Real.one_le_exp (by positivity : 0 ≤ C₀ * L * (eta ^ a₀)⁻¹)).trans (le_add_of_nonneg_right he)
  rw [show ((Fintype.card J : ℝ) * (H * eta⁻¹) * T ^ Fintype.card J) * (1/2 : ℝ)^(M j) =
    (Fintype.card J : ℝ) * ε * T ^ Fintype.card J by unfold ε; ring]
  refine product_chart index hT he u (fun a x => f (m a) (φ a x)) good
    ?_ ?_
  · intro a x hx
    exact add_le_add (hg (m a) L eta (zero_le_one.trans hL) hη (hm a) (φ a x)
      ((show eta ≤ 4 * eta by linarith).trans (hu a x hx).2.1)) le_rfl
  intro a
  obtain ⟨p,hd,hp,_,h⟩ := hj' (m a) L hL (hm a)
  refine ⟨p,hd,hp,?_⟩
  intro x hx
  obtain ⟨hn,hh,hz⟩ := hu a x hx
  rw [hz]
  exact h _ hn hh

end Q484.PositiveSection




import Q484.Readout.ProductSeries
import Q484.Readout.SeriesUnique

namespace Q484.Readout
open Q484.Smooth MvPolynomial
open scoped NumberField

set_option maxHeartbeats 1300000

theorem transferCircle {F σ : Type} [Field F] [NumberField F] {n d : ℕ}
    (ψ : F →+* ℂ) (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
    (x : F) (b : Option (Fin n) → σ → (Fin n → ℕ) → F)
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F)
    (a : (Fin d → ℕ) → F) (r : ℝ) (hr : 0 < r)
    (z : (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × σ) → ℂ)
    (h0 : ∀ w, (∀ j, ‖w j‖ = 1) → z w (.inl ()) = ψ x + (r : ℂ) * w i)
    (hs : ∀ w, (∀ j, ‖w j‖ = 1) → ∀ j u,
      HasSum (fun k => ψ (b j u k) * ∏ l, ((r : ℂ) * w (e j l)) ^ k l) (z w (.inr (j,u))))
    (ha : ∀ w, (∀ j, ‖w j‖ = 1) →
      HasSum (fun k => ψ (a k) * (r : ℂ) ^ (∑ j, k j) * ∏ j, w j ^ k j)
        (eval (z w) (MvPolynomial.map ψ q)))
    (s : ℝ) (v : Fin d → ℂ) (y : Unit ⊕ (Option (Fin n) × σ) → ℂ)
    (hy : y (.inl ()) = ψ x + (s : ℂ) * v i)
    (hb : ∀ j u, HasSum (fun k => ψ (b j u k) * ∏ l, ((s : ℂ) * v (e j l)) ^ k l)
      (y (.inr (j,u)))) :
    HasSum (fun k => ψ (a k) * (s : ℂ) ^ (∑ j, k j) * ∏ j, v j ^ k j)
      (eval y (MvPolynomial.map ψ q)) := by
  let T := Option { w : Fin d → ℂ // ∀ j, ‖w j‖ = 1 }
  let R : T → ℂ := fun t => t.elim (s : ℂ) (fun _ => (r : ℂ))
  let W : T → Fin d → ℂ := fun t => t.elim v (fun w => w.val)
  let Z : T → Unit ⊕ (Option (Fin n) × σ) → ℂ := fun t => t.elim y (fun w => z w.val)
  have clear (c : F) : IdealClears (⊥ : Ideal (𝓞 F)) c := by
    intro l hl
    have he : l = 0 := hl
    exact ⟨0, by simp [he]⟩
  have hj (j u) : JetClears (⊥ : Ideal (𝓞 F)) ⊥ 1 0 (b j u) := by
    intro k _
    rw [pow_one]
    exact (clear (b j u k)).restrict (Ideal.mul_le_left.trans Ideal.mul_le_left)
  have h := productSeries (fun _ : T => ψ) (fun t l => R t * W t l) ⊥ ⊥ 0 i e x (clear x)
    b hj Z (by rintro (_ | w); exact hy; exact h0 w.val w.property)
      (by rintro (_ | w); exact hb; exact hs w.val w.property)
  obtain ⟨G,_,_,hG⟩ := integralSeries_radius (fun _ : T => ψ) W ⊥ ⊥ 0 Z R h
  have he := series_unique_field ψ hr a (fun k => ∑ j ∈ q.support, q.coeff j * G j k)
    (fun w => eval (z w) (MvPolynomial.map ψ q)) ha
    (fun w hw => hG q (some ⟨w,hw⟩))
  rw [funext he]
  exact hG q none

end Q484.Readout


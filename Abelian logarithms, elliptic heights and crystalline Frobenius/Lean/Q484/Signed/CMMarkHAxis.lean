import Q484.Signed.CMMarkCoordinateBounds
import Q484.Signed.CMMarkAxisTaylor

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField

variable {I J F K : Type} [NormedField F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut : ℕ} {x y b : ℕ → F} {g₂ : F}

theorem cm_mark_h_axis (σ : F →+* K) (jet : HJet x y b g₂)
    (hx : ∃ z : 𝓞 F, (base : F) * x 0 = algebraMap (𝓞 F) F z)
    (hy : ∃ z : 𝓞 F, (base : F)^2 * y 0 = algebraMap (𝓞 F) F z)
    (hb : ∃ z : 𝓞 F, (base : F) * b 0 = algebraMap (𝓞 F) F z)
    (hg : ∃ z : 𝓞 F, (base : F)^3 * g₂ / 2 = algebraMap (𝓞 F) F z)
    {B : ℝ} (hB : 1 ≤ B)
    (hx' : ‖σ (x 0)‖ ≤ B) (hy' : ‖σ (y 0)‖ ≤ B^2) (hb' : ‖σ (b 0)‖ ≤ B)
    (hg' : ‖σ g₂ / 2‖ ≤ B^3) 
    (ξ : MarkIndex I J) (c : I → F) (z : MarkParam I J → K) (R : MarkParam I J → ℝ)
    (w : F) (L : ℕ) (hw : ∃ a : 𝓞 F, (N : F) * w = algebraMap (𝓞 F) F a)
    (hf : 1 ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖z (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (hw' : ‖σ w‖ * B * (p : ℝ) * R (.inl ξ) ≤ 1)
    {m : ℕ} (S : Finset (Fin m → ℕ)) (axis : Fin m)
    (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S) :
    let ok := fun (d : ℕ → F) (r : ℕ) =>
      let a := fun t : Fin m → ℕ => if ∀ i, i ≠ axis → t i = 0 then
        ∑ j : Fin (L+1), σ (cmMarkTaylorCoeff d w (∑ i, t i) j.val) * z (.inl ξ)^j.val
        else 0
      CMMarkWeighted c ((eval z).comp (MvPolynomial.map σ)) R base N factor cut
        (fun t : ↥S => ∑ i, t.val i) r 0 (B^r) 0 1 (B * (p : ℝ)) (cmJetMatrix S a)
    ok x 1 ∧ ok y 2 ∧ ok b 1 := by
  let h := cm_mark_coordinate_bounds σ jet hx hy hb hg hB hx' hy' hb' hg'
  have hb₀ := zero_le_one.trans hB
  exact ⟨cm_mark_axis_taylor p ξ c σ z R x w L (fun i => (h i).1.1)
      hw hf hR hξ (pow_nonneg hb₀ _) hb₀ (fun i => (h i).1.2) hw' S axis hS,
    cm_mark_axis_taylor p ξ c σ z R y w L (fun i => (h i).2.1.1)
      hw hf hR hξ (pow_nonneg hb₀ _) hb₀ (fun i => (h i).2.1.2) hw' S axis hS,
    cm_mark_axis_taylor p ξ c σ z R b w L (fun i => (h i).2.2.1)
      hw hf hR hξ (pow_nonneg hb₀ _) hb₀ (fun i => (h i).2.2.2) hw' S axis hS⟩

end Q484.Signed

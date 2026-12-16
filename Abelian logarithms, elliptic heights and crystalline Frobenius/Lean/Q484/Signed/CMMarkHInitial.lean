import Q484.Signed.CMMarkHAxis


namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField

variable {I J F K : Type} [NormedField F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut : ℕ} {x y b : ℕ → F} {g₂ : F}

theorem cm_mark_h_initial (h2 : 2 ∣ base)
    (hx : ∃ z : 𝓞 F, (base : F) * x 0 = algebraMap (𝓞 F) F z)
    (hy : ∃ z : 𝓞 F, (base : F) * y 0 = algebraMap (𝓞 F) F z)
    (hb : ∃ z : 𝓞 F, (base : F) * b 0 = algebraMap (𝓞 F) F z)
    (hg : ∃ z : 𝓞 F, (base : F) * g₂ = algebraMap (𝓞 F) F z) :
    (∃ z : 𝓞 F, (base : F) * x 0 = algebraMap (𝓞 F) F z) ∧
    (∃ z : 𝓞 F, (base : F)^2 * y 0 = algebraMap (𝓞 F) F z) ∧
    (∃ z : 𝓞 F, (base : F) * b 0 = algebraMap (𝓞 F) F z) ∧
    (∃ z : 𝓞 F, (base : F)^3 * g₂ / 2 = algebraMap (𝓞 F) F z) := by
  refine ⟨hx, ?_, hb, ?_⟩
  · obtain ⟨a,ha⟩ := hy
    refine ⟨(base : 𝓞 F) * a, ?_⟩
    rw [map_mul, map_natCast, ← ha, pow_two, mul_assoc]
  · obtain ⟨a,ha⟩ := hg
    obtain ⟨m,hm⟩ := h2
    refine ⟨(base : 𝓞 F) * (m : 𝓞 F) * a, ?_⟩
    rw [map_mul, map_mul, map_natCast, map_natCast, ← ha, hm]
    push_cast
    ring

theorem cm_mark_h_axis_initial (σ : F →+* K) (jet : HJet x y b g₂) (h2 : 2 ∣ base)
    (hx : ∃ z : 𝓞 F, (base : F) * x 0 = algebraMap (𝓞 F) F z)
    (hy : ∃ z : 𝓞 F, (base : F) * y 0 = algebraMap (𝓞 F) F z)
    (hb : ∃ z : 𝓞 F, (base : F) * b 0 = algebraMap (𝓞 F) F z)
    (hg : ∃ z : 𝓞 F, (base : F) * g₂ = algebraMap (𝓞 F) F z)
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
  obtain ⟨hx₁,hy₁,hb₁,hg₁⟩ := cm_mark_h_initial h2 hx hy hb hg
  exact cm_mark_h_axis p σ jet hx₁ hy₁ hb₁ hg₁ hB hx' hy' hb' hg'
    ξ c z R w L hw hf hR hξ hw' S axis hS

end Q484.Signed

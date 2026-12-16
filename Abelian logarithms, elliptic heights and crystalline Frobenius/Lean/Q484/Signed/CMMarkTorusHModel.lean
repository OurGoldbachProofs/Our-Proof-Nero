import Q484.Signed.CMMarkTorusModel
import Q484.Signed.CMMarkHSeriesAnalytic

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField

variable {I J F K : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut d : ℕ} {B : ℝ}

theorem cm_mark_torus_h_model (S : Finset (Fin d → ℕ))
    (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (axis : Fin d) (g t q χ z : MarkIndex I J)
    (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (w : F) (L : ℕ)
    (hw : ∃ z : 𝓞 F, (N : F) * w = algebraMap (𝓞 F) F z)
    (hf : 1 ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hx : ∀ i, ‖x (.inl i)‖ ≤ R (.inl i) * (1/2))
    (hg : ‖σ w‖ * (p : ℝ) * R (.inl g) ≤ 1)
    (ht : ‖σ w‖ * (p : ℝ) * R (.inl t) * R (.inl q) ≤ 1)
    (hχ : ‖x (.inl χ)‖ ≤ B)
    (u : K) (hu : u = x (.inl χ) ∨ u = -x (.inl χ))
    (b : ℕ → F) (L₂ : Finset (ℕ × ℕ))
    (hd : ∀ j, ∃ u : 𝓞 F, ((base^(j+1) : ℕ) : F) * b j = algebraMap (𝓞 F) F u)
    (hd' : ∀ j, ‖σ (b j)‖ ≤ B^(j+1))
    (wz : F) (hy : ∃ y : 𝓞 F, (N : F) * wz = algebraMap (𝓞 F) F y)
    (hwz : ‖σ wz‖ * B * (p : ℝ) * R (.inl z) ≤ 1)
    (hs : B * (p : ℝ) * R (.inl q) ≤ 1)
    (hL : ∀ y ∉ L₂, L+1 ≤ y.1+y.2)
    (a a' : K) :
    let H := fun r : Fin d → ℕ => if ∀ i, i ≠ axis → r i = 0 then
      ∑' y : ℕ × ℕ, σ (((y.1 + ∑ i, r i).choose y.1 : F) *
        PowerSeries.coeff (y.1 + ∑ i, r i) (PowerSeries.coeff y.2 (cmMarkHSeries (bSeries b))) * wz^y.1) *
        (x (.inl z)^y.1 * x (.inl q)^y.2) else 0
    let jet := CMUnitJet c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut
      (fun r : ↥S => ∑ i, r.val i) (B * (p : ℝ)) ((1/2 : ℝ)^(L+1))
    jet (a • (1 : Matrix ↥S ↥S K)) (a' • 1) →
    ∃ M, jet ((a * NormedSpace.exp (σ w * x (.inl g)) *
      NormedSpace.exp (-(σ w) * x (.inl t) * x (.inl q))) •
      (cmJetMatrix S H * cmJetMatrix S (cmMarkChiAxis axis u))) M := by
  intro H jet ha
  obtain ⟨hm,he⟩ := cm_mark_h_series_analytic (cut := cut) p z q c σ x R b wz L₂ hd hy hf
    hR (hx z) (hx q) ((norm_nonneg _).trans hχ) hd' hwz hs (L+1) hL S axis hS
  exact cm_mark_torus_model p S hS axis g t q χ c σ x R w L hw hf hR hx hg ht hχ u hu
    a a' (cmJetMatrix S H) _ ha (CMUnitJet.of_zero_one hm he)

end Q484.Signed

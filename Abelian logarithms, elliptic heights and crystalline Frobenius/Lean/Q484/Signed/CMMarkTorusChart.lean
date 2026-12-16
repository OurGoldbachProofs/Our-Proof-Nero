import Q484.Signed.CMMarkTorusHModel
import Q484.Signed.CMMarkRootAxis
import Q484.Signed.CMMarkChartUnit

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField

variable {I J F K : Type} [NormedField F] [NumberField F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut d : ℕ} {B : ℝ}

theorem cm_mark_torus_chart (S : Finset (Fin d → ℕ))
    (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (axis : Fin d) (g t q χ z : MarkIndex I J)
    (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (w : F) (L : ℕ)
    (hw : ∃ z : 𝓞 F, (N : F) * w = algebraMap (𝓞 F) F z)
    (hf : 6 ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hx : ∀ i, ‖x (.inl i)‖ ≤ R (.inl i) * (1/2))
    (hg : ‖σ w‖ * (p : ℝ) * R (.inl g) ≤ 1)
    (ht : ‖σ w‖ * (p : ℝ) * R (.inl t) * R (.inl q) ≤ 1)
    (hχ : ‖x (.inl χ)‖ ≤ B)
    (u : K) (hu : u = x (.inl χ) ∨ u = -x (.inl χ))
    (b : ℕ → F) (L₂ : Finset (ℕ × ℕ))
    (hd : ∀ j, ∃ u : 𝓞 F, (((base^4)^(j+1) : ℕ) : F) * b j = algebraMap (𝓞 F) F u)
    (hd' : ∀ j, ‖σ (b j)‖ ≤ B^(j+1))
    (wz : F) (hy : ∃ y : 𝓞 F, (N : F) * wz = algebraMap (𝓞 F) F y)
    (hwz : ‖σ wz‖ * B * (p : ℝ) * R (.inl z) ≤ 1)
    (hs : B * (p : ℝ) * R (.inl q) ≤ 1)
    (hL : ∀ y ∉ L₂, L+1 ≤ y.1+y.2)
    (hB : 1 ≤ B) (ρ : F) (hN : 0 < N) (hρ : ρ^N = 1)
    (axisY : Fin d) (e : K) (he : e = 1 ∨ e = -1)
    {E : WeierstrassCurve F} {v : PowerSeries F} (D : SigmaFormalChart E v)
    (h₂ : IsIntegral ℤ ((base : F) * E.a₂))
    (h₄ : IsIntegral ℤ ((base : F) * E.a₄))
    (h₆ : IsIntegral ℤ ((base : F) * E.a₆))
    (hr : R (.inl q) * (p : ℝ)^6 ≤ ‖((base^4 : ℕ) : K)‖) :
    let H := fun r : Fin d → ℕ => if ∀ i, i ≠ axis → r i = 0 then
      ∑' y : ℕ × ℕ, σ (((y.1 + ∑ i, r i).choose y.1 : F) *
        PowerSeries.coeff (y.1 + ∑ i, r i) (PowerSeries.coeff y.2 (cmMarkHSeries (bSeries b))) * wz^y.1) *
        (x (.inl z)^y.1 * x (.inl q)^y.2) else 0
    let jet := CMUnitJet c ((eval x).comp (MvPolynomial.map σ)) R (base^4) N factor cut
      (fun r : ↥S => ∑ i, r.val i) (B * (p : ℝ)) ((1/2 : ℝ)^(L+1))
    let val := fun Q => hValue (PowerSeries.map σ Q) (x (.inl q))
    ∃ a b' : K, a * val (bernardiSeries v) = val D.t ∧ b' * val D.t = val (bernardiSeries v) ∧
      a*b' = 1 ∧ ∀ y ∈ ({a,b'} : Set K), ∃ M,
      jet ((σ ρ • cmJetMatrix S (cmMarkChiAxis axisY e)) * ((y * NormedSpace.exp (σ w * x (.inl g)) *
      NormedSpace.exp (-(σ w) * x (.inl t) * x (.inl q))) •
      (cmJetMatrix S H * cmJetMatrix S (cmMarkChiAxis axis u)))) M := by
  intro H jet val
  have hb : 0 ≤ B * (p : ℝ) := mul_nonneg (zero_le_one.trans hB) (by positivity)
  have hδ : 0 ≤ (1/2 : ℝ)^(L+1) := by positivity
  obtain ⟨a,b',ha,hb',hab,hap,hbp⟩ := cm_mark_chart_unit (N := N) (cut := cut) p
    (fun r : ↥S => ∑ i, r.val i) q c σ x R D L h₂ h₄ h₆ hf hR (hx q) hr hb
  refine ⟨a,b',ha,hb',hab,?_⟩
  intro y hy'
  have hscl : ∃ t' : K, jet (y • (1 : Matrix ↥S ↥S K)) (t' • 1) := by
    rcases Set.mem_insert_iff.mp hy' with rfl | h
    · exact hap
    · rw [Set.mem_singleton_iff.mp h]
      exact hbp
  obtain ⟨y',hyy⟩ := hscl
  obtain ⟨M,hm⟩ := cm_mark_torus_h_model p S hS axis g t q χ z c σ x R w L hw
    (by omega : 1 ≤ factor) hR hx hg ht hχ u hu b L₂ hd hd' wz hy hwz hs hL y y' hyy
  have hy' := cm_mark_root_axis_signed (base := base^4) (factor := factor) (cut := cut)
    p c σ x R g axisY S hS ρ hN hρ hR hB hδ e he
  exact ⟨_,hy'.mul hm hR hb hδ⟩

end Q484.Signed

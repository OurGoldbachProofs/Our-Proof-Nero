import Q484.Signed.CMMarkTorusUnitJet
import Q484.Signed.CMMarkChiAxis

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField

variable {I J F K : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut d : ℕ} {B : ℝ}

theorem cm_mark_torus_model (S : Finset (Fin d → ℕ))
    (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (axis : Fin d) (g t q χ : MarkIndex I J)
    (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (w : F) (L : ℕ)
    (hw : ∃ z : 𝓞 F, (N : F) * w = algebraMap (𝓞 F) F z)
    (hf : 1 ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hx : ∀ i, ‖x (.inl i)‖ ≤ R (.inl i) * (1/2))
    (hg : ‖σ w‖ * (p : ℝ) * R (.inl g) ≤ 1)
    (ht : ‖σ w‖ * (p : ℝ) * R (.inl t) * R (.inl q) ≤ 1)
    (hχ : ‖x (.inl χ)‖ ≤ B)
    (u : K) (hu : u = x (.inl χ) ∨ u = -x (.inl χ))
    (a a' : K) (H H' : Matrix ↥S ↥S K) :
    let jet := CMUnitJet c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut
      (fun r : ↥S => ∑ i, r.val i) (B * (p : ℝ)) ((1/2 : ℝ)^(L+1))
    jet (a • (1 : Matrix ↥S ↥S K)) (a' • 1) → jet H H' →
    ∃ M, jet ((a * NormedSpace.exp (σ w * x (.inl g)) *
      NormedSpace.exp (-(σ w) * x (.inl t) * x (.inl q))) •
      (H * cmJetMatrix S (cmMarkChiAxis axis u))) M := by
  intro jet ha hH
  let rank := fun r : ↥S => ∑ i, r.val i
  have hB : 0 ≤ B * (p : ℝ) := mul_nonneg ((norm_nonneg _).trans hχ) (by positivity)
  have hδ : 0 ≤ (1/2 : ℝ)^(L+1) := by positivity
  obtain ⟨_,h₁⟩ := cm_mark_torus_unit_jet (base := base) (cut := cut)
    p rank g c σ x R w L hw hf hR (hx g) hg hB
  obtain ⟨z,hz⟩ := hw
  have hw' : ∃ u : 𝓞 F, (N : F) * (-w) = algebraMap (𝓞 F) F u :=
    ⟨-z, by rw [map_neg,mul_neg,hz]⟩
  obtain ⟨_,h₂⟩ := cm_mark_torus_pair_jet (base := base) (cut := cut)
    p rank t q c σ x R (-w) L hw' hf hR (hx t) (hx q)
      (by rw [map_neg,norm_neg]; exact ht) hB
  have h₃ := cm_mark_chi_axis_unit (base := base) (N := N) (factor := factor)
    (cut := cut) p c σ x R χ axis S hS u hu hχ hδ
  have h := ((CMUnitJet.mul ha h₁ hR hB hδ).mul h₂ hR hB hδ).mul
    (CMUnitJet.mul hH h₃ hR hB hδ) hR hB hδ
  simp only [map_neg, Matrix.smul_mul, Matrix.one_mul, smul_smul] at h
  exact ⟨_,h⟩

end Q484.Signed

import Q484.Criterion.OriginalInside
import Q484.Criterion.EnlargedMember
import Q484.Criterion.ScaledCover
import Q484.Criterion.OriginalApprox

namespace Q484.Criterion

open NumberField Q484.Readout Q484.Spectral
open scoped NumberField

variable {F J : Type} [Field F] [NumberField F] [Fintype J]

/-- One choice of multiplier supplies the original trace error, the
off-set dyadic divisibility and the selected nonarchimedean size bounds. -/
theorem originalMultiplier (cover : CenteredDiscCover F)
    (q : ℕ) (s : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (hs : ∀ v ∈ s, v.IsMaximal) (hn : ∀ v ∈ s, v ≠ ⊥)
    (R : Ideal (𝓞 F) → Subring F)
    (loc : ∀ m : Ideal (𝓞 F), m.IsMaximal → ∀ z u : 𝓞 F,
      u ∉ m → algebraMap (𝓞 F) F z / algebraMap (𝓞 F) F u ∈ R m)
    (K : ↥s → Type) [∀ v, NormedField (K v)] (τ : ∀ v, F →+* K v)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖τ v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ u : 𝓞 F, u ∉ v.val → ‖τ v (algebraMap (𝓞 F) F u)‖ = 1)
    (b : ↥s → 𝓞 F) (hb : ∀ v, b v ∈ v.val ^ e v.val) (P : ℝ)
    (hP : ∀ v, 1 ≤ ‖τ v (algebraMap (𝓞 F) F (b v))‖ * (2 : ℝ) ^ P)
    (d : F) (hd : d ≠ 0)
    (hc : discCost (enlargedIdeal q s e) + (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ d‖) /
      (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ))
    (A : J → F) (Y : J → ℝ) (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    {δ M : ℝ} (realErr : ‖traceVector Y - traceVector (fun j => (σ₀ (A j)).re)‖ ≤ δ)
    (size : ∀ σ, ‖embeddedArray A σ‖ ≤ M) :
    ∃ η : F, (∀ v, ‖τ v η‖ ≤ (2 : ℝ)^P) ∧
      (∀ m : Ideal (𝓞 F), m.IsMaximal → m ∉ s →
        localMultiple (2 ^ q) (R m : Set F) (2 ^ q * η)) ∧
      ‖traceVector Y - rawVector (2 ^ q * η) (d • A)‖ ≤
        δ + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M := by
  obtain ⟨ξ,hξ,hcenter⟩ := scaledCover cover _ (enlargedIdeal_ne_zero q s e hn) q d hd hc σ₀
  obtain ⟨η,hη,rfl⟩ := enlarged_member q s e ξ hξ
  have hH : (∏ v ∈ s, v ^ e v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv => pow_ne_zero _ (hn v hv)
  refine ⟨η, fun v => original_inside s e hs hH η hη v.val v.property (τ v)
    (hint v) (hunit v) (b v) (hb v) P (hP v), original_outside q s e hs hH R loc η hη,
    originalApprox_scaled _ _ _ _ _ hne _ ?_ realErr size⟩
  intro σ
  change ‖σ (2 ^ q * η * d) - halfCenter σ₀ σ‖ ≤ _
  simpa only [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, zpow_neg,
    zpow_natCast] using hcenter σ

end Q484.Criterion

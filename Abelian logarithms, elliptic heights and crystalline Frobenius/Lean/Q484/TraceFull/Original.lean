import Q484.TraceFull.LocalRing
import Q484.Local.EnvelopeIdeal
import Q484.Division.Disc
import Q484.Criterion.OriginalMultiplier

namespace Q484.TraceFull
open NumberField Module Q484.Readout Q484.Criterion Q484.Local Q484.Smooth
open Q484.Spectral Q484.Upper Q484.Division
open scoped NumberField nonZeroDivisors

variable {F U V : Type} [Field F] [NumberField F]

/-- Multiplication by the full clearing ideal, including sums of products. -/
theorem original_clear (I : FractionalIdeal (𝓞 F)⁰ F) (G : Ideal (𝓞 F))
    (ξ x : F) (hξ : ξ ∈ I * (G : FractionalIdeal (𝓞 F)⁰ F))
    (hx : IdealClears G x) : ξ * x ∈ I := by
  change ξ ∈ (I : Submodule (𝓞 F) F) *
    ((G : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) at hξ
  change ξ * x ∈ (I : Submodule (𝓞 F) F)
  refine Submodule.mul_induction_on hξ ?_ ?_
  · intro a ha b hb
    obtain ⟨y,hy,rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hb
    obtain ⟨z,hz⟩ := hx y hy
    rw [mul_assoc, hz, mul_comm]
    exact (I : Submodule (𝓞 F) F).smul_mem z ha
  · intro a b ha hb
    rw [add_mul]
    exact (I : Submodule (𝓞 F) F).add_mem ha hb

theorem original_cost (I : FractionalIdeal (𝓞 F)⁰ F) (hI : I ≠ 0)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥) (t : ℕ) {H : ℝ}
    (hn : normalizedLogNorm G ≤ H) :
    discCost (I * ((G ^ t : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)) ≤
      discCost I + t * (H / Real.log 2) := by
  have hi : (FractionalIdeal.absNorm I : ℝ) ≠ 0 := by
    exact_mod_cast mt FractionalIdeal.absNorm_eq_zero_iff.mp hI
  have hg : (Ideal.absNorm G : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hG)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hn (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))
    (Nat.cast_nonneg t)))
  rw [discCost, discCost, map_mul, FractionalIdeal.coeIdeal_absNorm, map_pow]
  push_cast
  unfold Real.logb Q484.Smooth.normalizedLogNorm
  rw [Real.log_mul hi (pow_ne_zero t hg), Real.log_pow]
  exact le_of_eq (by ring)

variable [Fintype U] [Fintype V]

set_option maxHeartbeats 1200000 in
/-- Lines 4738–4760. A single multiplier works for the original array,
including zero entries, without choosing a principal generator. -/
theorem original_select (fw : complexBallApproximation F)
    (q t : ℕ) (places : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (hs : ∀ v ∈ places, v.IsMaximal) (hn : ∀ v ∈ places, v ≠ ⊥)
    (K : ↥places → Type) [∀ v, NormedField (K v)] (embed : ∀ v, F →+* K v)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ u : 𝓞 F, u ∉ v.val → ‖embed v (algebraMap (𝓞 F) F u)‖ = 1)
    (b : ↥places → 𝓞 F) (hb : ∀ v, b v ∈ v.val ^ e v.val) (P : ℝ)
    (hP : ∀ v, 1 ≤ ‖embed v (algebraMap (𝓞 F) F (b v))‖ * (2 : ℝ) ^ (P / 3))
    (M : Matrix U V F) (A : ((Fin t → U) × (Fin t → V)) → F)
    (hA : ∀ j, A j = ∏ k, M (j.1 k) (j.2 k)) {H : ℝ}
    (env : jointEnvelope (fun z => ∃ i j, M i j = z) H)
    (budget : discCost (enlargedIdeal q places e) + t * (H / Real.log 2) ≤ -(q : ℝ))
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (Y : ((Fin t → U) × (Fin t → V)) → ℝ) {δ B : ℝ}
    (realErr : ‖traceVector Y - traceVector (fun j => (σ₀ (A j)).re)‖ ≤ δ)
    (size : ∀ σ, ‖embeddedArray A σ‖ ≤ B) :
    ∃ ξ : F, (∀ v, ‖embed v ξ‖ ≤ (2 : ℝ) ^ (P / 3)) ∧
      (∀ m : Ideal (𝓞 F), m.IsMaximal → m ∉ places → ∀ j,
        localMultiple (2 ^ q) (nodeRing F m : Set F) (ξ * A j)) ∧
      ‖traceVector Y - rawVector ξ A‖ ≤
        δ + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * B := by
  obtain ⟨G, hG, hnorm, hc⟩ := jointEnvelope.ideal env
  have hI := enlargedIdeal_ne_zero q places e hn
  obtain ⟨ξ, hξ, hcenter⟩ := originalCover (centeredDiscCover_of_fw fw) _
    (mul_ne_zero hI (FractionalIdeal.coeIdeal_ne_zero.mpr (pow_ne_zero t hG))) q
    ((original_cost _ hI G hG t hnorm).trans budget) σ₀
  have hmem : ξ ∈ enlargedIdeal q places e := by
    simpa only [mul_one] using original_clear _ _ ξ 1 hξ (fun a _ => ⟨a, mul_one _⟩)
  refine ⟨ξ, ?_, nodeRing_outside q places e hs hn ξ A ?_,
    originalApprox ξ A Y σ₀ hne q ?_ realErr size⟩
  · intro v
    obtain ⟨η, hη, hEq⟩ := enlarged_member q places e ξ hmem
    have hH : (∏ w ∈ places, w ^ e w) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun w hw => pow_ne_zero _ (hn w hw)
    have he := original_inside places e hs hH η hη v.val v.property (embed v)
      (hint v) (hunit v) (b v) (hb v) (P / 3) (hP v)
    have htwo : ‖embed v ((2 : F)^q)‖ ≤ 1 := by
      simpa only [map_pow, map_ofNat] using hint v (2 ^ q)
    rw [hEq, map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) htwo).trans he
  · intro j
    apply original_clear _ _ ξ _ hξ
    rw [hA]
    exact idealClearsFinProduct _ (fun k => hc _ ⟨j.1 k, j.2 k, rfl⟩)
  · intro σ
    change ‖σ ξ - halfCenter σ₀ σ‖ ≤ _
    simpa only [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      zpow_neg, zpow_natCast] using hcenter σ

end Q484.TraceFull


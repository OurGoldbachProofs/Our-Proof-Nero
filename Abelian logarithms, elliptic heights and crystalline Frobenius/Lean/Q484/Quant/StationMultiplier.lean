import Q484.HeightGrid.Multiplier
import Q484.Quant.StationReceive

namespace Q484.Quant
open NumberField IsDedekindDomain Q484.Criterion Q484.Readout Q484.Division Q484.Local Q484.Upper

set_option maxHeartbeats 1200000 in
theorem station_multiplier {F Base J : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [Fintype J]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (fw : complexBallApproximation F) (q : ℕ) (e : Ideal (𝓞 F) → ℕ)
    (b : ↥(primesOverFinset place (𝓞 F)) → 𝓞 F) (hb : ∀ v, b v ∈ v.val ^ e v.val)
    (P : ℝ) (hP : ∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
      (algebraMap (𝓞 F) F (b v))‖ * (2 : ℝ)^P)
    (d : 𝓞 F) (hd : d ≠ 0) (A : J → F)
    (hclear : ∀ j, ∃ z : 𝓞 F, algebraMap (𝓞 F) F d * A j = algebraMap (𝓞 F) F z)
    (hc : discCost (enlargedIdeal q (primesOverFinset place (𝓞 F)) e) +
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ (algebraMap (𝓞 F) F d)‖) /
        (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ))
    (Y : J → ℝ) (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    {δ M : ℝ} (realErr : ‖traceVector Y - traceVector (fun j => (σ₀ (A j)).re)‖ ≤ δ)
    (size : ∀ σ, ‖embeddedArray A σ‖ ≤ M) :
    ∃ ξ : F, (∀ v, ‖algebraMap F (receiveField F p place v) ξ‖ ≤ (2 : ℝ)^P) ∧
      (∀ m : Ideal (𝓞 F), m.IsMaximal → m ∉ primesOverFinset place (𝓞 F) →
        ∃ u : 𝓞 F, u ∉ m ∧ algebraMap (𝓞 F) F u * ξ ∈ shiftIdeal q A) ∧
      ‖traceVector Y - rawVector ξ A‖ ≤
        δ + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M := by
  have hint (v : ↥(primesOverFinset place (𝓞 F))) (z : 𝓞 F) :
      ‖algebraMap F (receiveField F p place v) (algebraMap (𝓞 F) F z)‖ ≤ 1 :=
    (receive_localRing F p place v _).mpr (nodeRing_mem F v.val z)
  obtain ⟨η,hη,hout,herr⟩ := originalMultiplier (centeredDiscCover_of_fw fw) q
    (primesOverFinset place (𝓞 F)) e (receive_places_maximal F place) (receive_places_ne_bot F place)
    (nodeRing F) (nodeRing_loc F) (receiveField F p place)
    (fun v => algebraMap F (receiveField F p place v)) hint (receive_unit F p place)
    b hb P hP _ ((IsFractionRing.injective (𝓞 F) F).ne hd) hc A Y σ₀ hne realErr size
  rw [rawVector_smul] at herr
  refine ⟨_, ?_, ?_, herr⟩
  · intro v
    have ht := hint v (2^q)
    rw [map_pow, map_ofNat] at ht
    rw [map_mul, norm_mul, map_mul, norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (hint v d)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ht).trans (hη v))
  · intro m hm hs
    obtain ⟨r,hr,he⟩ := hout m hm hs
    obtain ⟨u,hu,z,hz⟩ := nodeRing_frac F m hm r hr
    refine ⟨u,hu,(mem_shiftIdeal q A _).mpr ?_⟩
    intro j
    obtain ⟨w,hw⟩ := hclear j
    refine ⟨z*w, ?_⟩
    rw [he, map_mul, ← hz, ← hw]
    ring

end Q484.Quant

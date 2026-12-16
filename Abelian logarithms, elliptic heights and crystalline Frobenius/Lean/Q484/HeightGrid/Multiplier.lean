import Q484.Criterion.OriginalMultiplier
import Q484.Division.Disc
import Q484.Division.ReceiveFW

namespace Q484.HeightGrid
open Q484.Criterion Q484.Spectral Q484.Readout Q484.Division Q484.Local
open NumberField IsDedekindDomain

set_option maxHeartbeats 1400000 in
theorem marked_multiplier {F Base T : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [Fintype T]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (fw : complexBallApproximation F) (q : ℕ) (e : Ideal (𝓞 F) → ℕ)
    (b : ↥(primesOverFinset place (𝓞 F)) → 𝓞 F) (hb : ∀ v, b v ∈ v.val ^ e v.val)
    (P : ℝ) (hP : ∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
      (algebraMap (𝓞 F) F (b v))‖ * (2 : ℝ)^P)
    (mult : F) (hmult : mult ≠ 0)
    (hc : discCost (enlargedIdeal q (primesOverFinset place (𝓞 F)) e) +
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ mult‖) / (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ))
    (A : T → F) (Y : T → ℝ) (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    {δ M : ℝ} (realErr : ‖traceVector Y - traceVector (fun j => (σ₀ (A j)).re)‖ ≤ δ)
    (size : ∀ σ, ‖embeddedArray A σ‖ ≤ M)
    (err : ↥(primesOverFinset place (𝓞 F)) → ℝ)
    (pos : ∀ v, 0 ≤ err v) (small : ∀ v, (2 : ℝ)^P * err v ≤ 1) :
    ∃ ξ : F, (∀ v, ‖algebraMap F (receiveField F p place v) ξ‖ * err v ≤
        ‖algebraMap F (receiveField F p place v) ((2 : F)^q)‖) ∧
      (∀ m : Ideal (𝓞 F), m.IsMaximal → m ∉ primesOverFinset place (𝓞 F) →
        localMultiple (2 ^ q) (Q484.Upper.nodeRing F m : Set F) ξ) ∧
      ‖traceVector Y - rawVector ξ (mult • A)‖ ≤
        δ + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M := by
  have hint (v : ↥(primesOverFinset place (𝓞 F))) (z : 𝓞 F) :
      ‖algebraMap F (receiveField F p place v) (algebraMap (𝓞 F) F z)‖ ≤ 1 :=
    (receive_localRing F p place v _).mpr (Q484.Upper.nodeRing_mem F v.val z)
  obtain ⟨η,hη,hout,herr⟩ := originalMultiplier (centeredDiscCover_of_fw fw) q
    (primesOverFinset place (𝓞 F)) e (receive_places_maximal F place) (receive_places_ne_bot F place)
    (Q484.Upper.nodeRing F) (Q484.Upper.nodeRing_loc F) (receiveField F p place)
    (fun v => algebraMap F (receiveField F p place v)) hint (receive_unit F p place)
    b hb P hP mult hmult hc A Y σ₀ hne realErr size
  refine ⟨2 ^ q * η, ?_, hout, herr⟩
  intro v
  rw [map_mul, norm_mul, mul_assoc]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((mul_le_mul_of_nonneg_right (hη v) (pos v)).trans (small v))

end Q484.HeightGrid


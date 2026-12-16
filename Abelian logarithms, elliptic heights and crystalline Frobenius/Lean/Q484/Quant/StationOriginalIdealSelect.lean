import Q484.Quant.StationIdealSelect
import Q484.Quant.StationRealError
import Q484.Quant.StationSize
import Q484.Quant.StationOriginalGap
import Q484.Quant.StationOriginalCost
import Q484.Quant.StationOriginalCard
import Q484.Quant.DiscEmbeddingStation
open Q484.Spectral
namespace Q484.Quant
open NumberField IsDedekindDomain Q484.Criterion Q484.Readout Q484.Division Q484.Local Q484.Smooth
open Q484.Scales Q484.Tensor Filter
open scoped Classical

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem station_original_ideal_select {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    {θ a : ℝ} (ha : 0 < a) (ht : 0 < θ) (ht' : θ < 1) (l e : ℕ) (B c : ℝ) :
    let α := θ*a/2
    ∀ᶠ i in atTop,
      let P := precision ((a+α)/2) (m i) (D i)
      let q := upperQ α (m i) (D i)
      let U := auxU k (m i)
      let copies := U^100
      ∀ {F State : Type} [Field F] [NumberField F] [Algebra Base F] [Fintype State] [DecidableEq State],
      complexBallApproximation F →
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m i ^ l : ℕ) : ℝ)^e →
      ∀ {height rows sizeN window : ℕ} (y : ℝ) (bits : ℕ) (E : Ideal (𝓞 F)) (hE : E ≠ ⊥)
    (source : (Fin (rows*window) × Bool) → ℤ → Matrix State State F)
    (index : Fin (rows*window) × Bool → ℕ → ℤ)
    (w : Fin (rows*window) × Bool → ℕ → F)
    (offset : Fin (rows*window) × Bool → Matrix State State F)
    (out : Matrix (sliceEndpoint height rows sizeN window) State F)
    (input : Matrix State (sliceEndpoint height rows sizeN window) F)
    (hw : ∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t k))
    (hoff : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (offset t i j))
    (hout : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j))
    (hi : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j))
    (hsource : ∀ t k, k ∈ waveIndices y → ∀ i j,
      IdealClears E (source t (index t k) i j)),
    ((rows*window+2 : ℕ) : ℝ) * (2 * bits + Real.logb 2 (Ideal.absNorm E : ℝ) / (Module.finrank ℚ F : ℝ)) ≤ (m i : ℝ) * smoothR (m i)^c →
    ∀ mass : ℝ, 0 ≤ mass → rows*window+1 ≤ U → 2*mass ≤ (m i : ℝ) * smoothR (m i)^c →
    let ops := (fun t => ∑ k ∈ waveIndices y, w t k • source t (index t k)) + offset
    let endpoint := sliceMatrix ops word out input
    let A := stationTensor copies endpoint
    let major := ((2:ℝ)^(2*mass))^(rows*window+2)
    let emb := fun v => algebraMap F (receiveField F p place v)
    let width := Fintype.card (sliceData height rows sizeN window)
    let Y := identityPower (rows*window) width copies ∘ streamEntries (rows*window) width copies
    width ≤ 2^U →
    ∀ (σ₀ : F →ₐ[ℚ] ℂ), conjEmbedding σ₀ ≠ σ₀ →
    (∀ u v, ‖stationIdentity u v - σ₀ (stationMatrix endpoint u v)‖ ≤ (2:ℝ)^(-((U:ℝ)^400))) →
    (∀ (σ : F →ₐ[ℚ] ℂ) i₁ j, ‖σ (endpoint i₁ j)‖ ≤ (2:ℝ)^((m i:ℝ)*smoothR (m i)^c)) →
    mass ≤ 10 * P ∧ ∃ (ξ : F) (charge : ↥(primesOverFinset place (𝓞 F)) → ℝ),
      (∀ v, ‖emb v ξ‖ * (major * major ^ copies) ≤ (2 : ℝ) ^ charge v) ∧
      (∀ v, charge v + q ≤ 30 * P) ∧
      (∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖emb v ((2 : F) ^ q)‖) ∧
      (∀ t : Ideal (𝓞 F), t.IsMaximal → t ∉ primesOverFinset place (𝓞 F) →
        ∃ u : 𝓞 F, u ∉ t ∧ algebraMap (𝓞 F) F u * ξ ∈ shiftIdeal q A) ∧
      ‖traceVector Y - rawVector ξ A‖ ≤
        (2:ℝ)^(-((U:ℝ)^380)) := by
  intro α
  have hα : 0 < α := by unfold α; positivity
  filter_upwards [station_ideal_select p place h hk ha ht ht' l e B c,
    station_original_cost h hk hα c (l*e+1), disc_station_degree h l e B,
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 8)] with i hsel hcost hdeg hu
  intro P q U copies F State _ _ _ _ _ fw hf height rows sizeN window y bits E hE source index w offset out input
    hw hoff hout hi hsource hb mass hm hr hmass ops endpoint A major emb width Y hwid σ₀ hne happrox hsize
  have hcard := station_original_card (U := U) hu (b := rows*window) (by omega) hwid
  have hδ := station_real_error copies endpoint σ₀ (by positivity) happrox
  have hM := station_size copies endpoint hsize
  obtain ⟨hmass',ξ,charge,hc,hch,hn,hshift,herr⟩ :=
    hsel fw hf y bits E hE source index w offset out input hw hoff hout hi hsource hb mass hm hr hmass
      Y σ₀ hne _ _ hδ hM
  refine ⟨hmass',ξ,charge,hc,hch,hn,hshift,herr.trans ?_⟩
  have hfield : Fintype.card (F →ₐ[ℚ] ℂ) ≤ m i ^ (l*e+1) := by
    rw [AlgHom.card]
    exact hdeg _ ((le_add_of_nonneg_right
      (show 0 ≤ Q484.Division.rootDiscr F from Real.rpow_nonneg (abs_nonneg _) _)).trans hf)
  have hcard' : Real.sqrt (Fintype.card (StationStreams (rows*window) width copies)) ≤
      (2:ℝ)^(U^110) := by
    rw [← Real.rpow_natCast, Nat.cast_pow]
    exact hcard
  have hc₁ := stationOriginalGap (U := U) hu (t := copies) rfl (Real.sqrt_nonneg _) hcard
    (ε := (2:ℝ)^(-((U:ℝ)^400))) (by positivity) le_rfl
  have hc₂ := hcost _ _ ((2:ℝ)^((m i:ℝ)*smoothR (m i)^c)) hfield (Real.sqrt_nonneg _) hcard' (by positivity) le_rfl
  refine (add_le_add hc₁ hc₂).trans ?_
  have hu8 : (8:ℝ) ≤ U := by exact_mod_cast (show 8 ≤ U from hu)
  have hu1 : (1:ℝ) ≤ U := by linarith
  have hpow := pow_le_pow_right₀ hu1 (show 381 ≤ 390 by decide)
  rw [pow_succ] at hpow
  rw [← two_mul] 
  have hex : (1:ℝ) + -((U:ℝ)^390) ≤ -((U:ℝ)^380) := by
    linarith only [hpow,one_le_pow₀ hu1 (n := 380),
      mul_le_mul_of_nonneg_left hu8 (by positivity : 0 ≤ (U:ℝ)^380)]
  simpa only [Real.rpow_one, Real.rpow_add (by norm_num : (0:ℝ) < 2)] using
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hex

end Q484.Quant



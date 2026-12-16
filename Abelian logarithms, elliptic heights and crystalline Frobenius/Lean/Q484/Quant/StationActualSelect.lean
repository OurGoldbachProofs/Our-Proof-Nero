import Q484.Quant.StationSelect
import Q484.Quant.StationArchCost
import Q484.Quant.StationEndpoint

namespace Q484.Quant
open NumberField IsDedekindDomain Q484.Criterion Q484.Readout Q484.Division Q484.Local Q484.Smooth
open Q484.Scales Q484.Tensor Filter
open scoped Classical

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem station_actual_select {Base : Type} [Field Base] [NumberField Base]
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
      ∀ {height rows sizeN window : ℕ} (y : ℝ) (bits z : ℕ)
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
      IsIntegral ℤ ((2 : F)^z * source t (index t k) i j)),
    (((2*bits+z)*(rows*window+2) : ℕ) : ℝ) ≤ (m i : ℝ) * smoothR (m i)^c →
    ∀ mass : ℝ, 0 ≤ mass → rows*window+1 ≤ U → 2*mass ≤ (m i : ℝ) * smoothR (m i)^c →
    let ops := (fun t => ∑ k ∈ waveIndices y, w t k • source t (index t k)) + offset
    let endpoint := sliceMatrix ops word out input
    let A := stationTensor copies endpoint
    let major := ((2:ℝ)^(2*mass))^(rows*window+2)
    let emb := fun v => algebraMap F (receiveField F p place v)
    ∀ (Y : StationStreams (rows*window) (Fintype.card (sliceData height rows sizeN window)) copies → ℝ)
      (σ₀ : F →ₐ[ℚ] ℂ), conjEmbedding σ₀ ≠ σ₀ →
    ∀ δ M : ℝ, ‖traceVector Y - traceVector (fun j => (σ₀ (A j)).re)‖ ≤ δ →
    (∀ σ, ‖embeddedArray A σ‖ ≤ M) →
    mass ≤ 10 * P ∧ ∃ (ξ : F) (charge : ↥(primesOverFinset place (𝓞 F)) → ℝ),
      (∀ v, ‖emb v ξ‖ * (major * major ^ copies) ≤ (2 : ℝ) ^ charge v) ∧
      (∀ v, charge v + q ≤ 30 * P) ∧
      (∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖emb v ((2 : F) ^ q)‖) ∧
      (∀ t : Ideal (𝓞 F), t.IsMaximal → t ∉ primesOverFinset place (𝓞 F) →
        ∃ u : 𝓞 F, u ∉ t ∧ algebraMap (𝓞 F) F u * ξ ∈ shiftIdeal q A) ∧
      ‖traceVector Y - rawVector ξ A‖ ≤
        δ + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M := by
  intro α
  have hα : 0 < α := by unfold α; positivity
  have hαa : α < a := by unfold α; nlinarith [mul_lt_mul_of_pos_right ht' ha]
  filter_upwards [station_select p place h hα hαa (max c 0 + 2), station_arch_cost h k l e B c,
    station_charge h hk c ha ht p] with i hsel harch hch
  intro P q U copies F State _ _ _ _ _ fw hf height rows sizeN window y bits z source index w offset out input
    hw hoff hout hi hsource hb mass hm hr hmass ops endpoint A major emb Y σ₀ hne δ M hall hsize
  have hden := stationEndpointIntegral y bits z source index w offset out input hw hoff hout hi hsource
  obtain ⟨ξ,hξ,hshift,herr⟩ := hsel fw _ copies endpoint hden (harch (F := F) _ hf hb) Y σ₀ hne δ M hall hsize
  obtain ⟨hmass',charge,hcost,hcharge,hnorm⟩ :=
    hch (receiveField F p place) emb ξ mass (rows*window) hm hr hmass hξ
  exact ⟨hmass',ξ,charge,hcost,hcharge,hnorm,hshift,herr⟩

end Q484.Quant


import Q484.Quant.StationMultiplier
import Q484.Quant.StationDen
import Q484.Quant.StationGain
import Q484.Quant.StationPrimePower
import Q484.Quant.StationFloor

namespace Q484.Quant
open NumberField IsDedekindDomain Q484.Criterion Q484.Readout Q484.Division Q484.Local Q484.Smooth
open Q484.Scales Q484.Tensor Filter
open scoped Classical

set_option maxHeartbeats 2200000 in
theorem station_select_cleared {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {m D : ℕ → ℕ} (h : PaperScale m D) {α a : ℝ} (hα : 0 < α) (ha : α < a) (c : ℝ) :
    ∀ᶠ i in atTop,
      let P := precision ((a+α)/2) (m i) (D i)
      let q := upperQ α (m i) (D i)
      ∀ {F : Type} [Field F] [NumberField F] [Algebra Base F],
      complexBallApproximation F →
      ∀ {height rows sizeN window : ℕ} (b : ℝ) (copies : ℕ)
        (endpoint : Matrix (sliceWords rows window × sliceEndpoint height rows sizeN window)
          (sliceEndpoint height rows sizeN window) F),
      ∀ (d : 𝓞 F), d ≠ 0 →
      (∀ j, ∃ z : 𝓞 F, algebraMap (𝓞 F) F d * stationTensor copies endpoint j = algebraMap (𝓞 F) F z) →
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ (algebraMap (𝓞 F) F d)‖) /
        (Module.finrank ℚ F : ℝ) ≤ b * copies →
      Real.logb 2 (Module.finrank ℚ F : ℝ) +
        Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
        (b : ℝ) * copies ≤ (m i : ℝ) * smoothR (m i)^c →
      let A := stationTensor copies endpoint
      ∀ (Y : StationStreams (rows*window) (Fintype.card (sliceData height rows sizeN window)) copies → ℝ)
        (σ₀ : F →ₐ[ℚ] ℂ), conjEmbedding σ₀ ≠ σ₀ →
      ∀ δ M : ℝ, ‖traceVector Y - traceVector (fun j => (σ₀ (A j)).re)‖ ≤ δ →
      (∀ σ, ‖embeddedArray A σ‖ ≤ M) →
      ∃ ξ : F, (∀ v, ‖algebraMap F (receiveField F p place v) ξ‖ ≤ (2 : ℝ)^(P/3)) ∧
        (∀ t : Ideal (𝓞 F), t.IsMaximal → t ∉ primesOverFinset place (𝓞 F) →
          ∃ u : 𝓞 F, u ∉ t ∧ algebraMap (𝓞 F) F u * ξ ∈ shiftIdeal q A) ∧
        ‖traceVector Y - rawVector ξ A‖ ≤
          δ + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hv : 1 < (Ideal.absNorm place : ℝ) := by
    let v : HeightOneSpectrum (𝓞 Base) := ⟨place, inferInstance, NeZero.ne place⟩
    exact_mod_cast (show 1 < Ideal.absNorm place from HeightOneSpectrum.one_lt_absNorm v)
  have hlog {x : ℝ} (hx : 1 < x) : 0 < Real.logb 2 x := div_pos (Real.log_pos hx) (Real.log_pos (by norm_num))
  have hC := div_pos (hlog hv)
    (show 0 < (Module.finrank ℚ Base : ℝ) by exact_mod_cast Module.finrank_pos)
  filter_upwards [station_floor h hα ha (hlog hp) hC c] with i hi
  obtain ⟨n,hn,hgain⟩ := hi
  rw [← mul_div_assoc] at hgain
  intro P q F _ _ _ fw height rows sizeN window b copies endpoint d hd hclear hlogd hcost A Y σ₀ hne δ M hall hsize
  obtain ⟨hb,hP⟩ := station_prime_power F p place n (P/3) hn

  refine station_multiplier p place fw q (fun v => place.ramificationIdx' v * n)
    (fun _ => (p : 𝓞 F)^n) hb (P/3) hP _ hd A hclear ?_ Y σ₀ hne hall hsize
  rw [station_disc_cost p place (NeZero.ne place) _ (receive_places_maximal F place) rfl
    (receive_places_ne_bot F place) q n]
  unfold q
  linarith only [hcost,hgain,hlogd]

end Q484.Quant



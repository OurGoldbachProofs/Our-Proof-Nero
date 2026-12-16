import Q484.Quant.StationIdealSelect
import Q484.Upper.NodeLocal

namespace Q484.HeightGrid
open NumberField IsDedekindDomain Filter Q484.Scales Q484.Smooth Q484.Quant
open Q484.Criterion Q484.Readout Q484.Division Q484.Local Q484.Tensor
open scoped Classical

theorem station_path_cancel {F X Y : Type} [Field F] (t : ℕ) (A : Matrix X Y F)
    (d : F) (hd : d ≠ 0) (i : Fin t → X) (j : Fin t → Y) :
    (d ^ t)⁻¹ * pathTensor (d • A) i j = pathTensor A i j := by
  simp only [pathTensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact inv_mul_cancel_left₀ (pow_ne_zero _ hd) _

set_option maxHeartbeats 2400000 in
theorem eventual_station_multiplier {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {μ Δ : ℕ → ℕ} (paper : PaperScale μ Δ) {α a : ℝ} (hα : 0 < α) (ha : α < a)
    (k e : ℕ) (B c : ℝ) :
    ∀ᶠ idx in atTop,
      let q := upperQ α (μ idx) (Δ idx)
      ∃ n : ℕ, ∀ {F X Y : Type} [Field F] [NumberField F] [Algebra Base F],
      complexBallApproximation F →
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * (μ idx : ℝ)^e →
      ∀ (height : ℝ), precision ((a+α)/2) (μ idx) (Δ idx) / 3 ≤ height →
      ∀ (t : ℕ), (t : ℝ) ≤ (auxU k (μ idx) : ℝ)^100 →
      ∀ (D : Ideal (𝓞 F)), D ≠ ⊥ →
      discCost (D : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) + Real.logb 2 3 ≤
        (μ idx : ℝ) * smoothR (μ idx)^c →
      ∀ (A : Matrix X Y F), (∀ i j, IdealClears D (A i j)) →
      ∃ d : 𝓞 F, d ∈ D ∧ d ≠ 0 ∧
      let z := algebraMap (𝓞 F) F d
      let mult := z ^ t
      let den := fun _ : ↥(primesOverFinset place (𝓞 F)) => (p : 𝓞 F)^n
      let exp := fun v : Ideal (𝓞 F) => place.ramificationIdx' v * n
      (∀ v, den v ∈ v.val ^ exp v.val) ∧
      (∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
        (algebraMap (𝓞 F) F (den v))‖ * (2 : ℝ)^height) ∧
      mult ≠ 0 ∧
      discCost (enlargedIdeal q (primesOverFinset place (𝓞 F)) exp) +
        (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ mult‖) / (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ) ∧
      (∀ m : Ideal (𝓞 F), ∀ i j, (z • A) i j ∈ Q484.Upper.nodeRing F m) ∧
      (∀ (i : Fin t → X) (j : Fin t → Y), mult⁻¹ * pathTensor (z • A) i j = pathTensor A i j) ∧
      (∀ σ : F →ₐ[ℚ] ℂ, ‖σ z‖ ≤ 3 * (2 : ℝ) ^
        discCost (D : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hv : 1 < (Ideal.absNorm place : ℝ) := by
    let v : HeightOneSpectrum (𝓞 Base) := ⟨place, inferInstance, NeZero.ne place⟩
    exact_mod_cast (show 1 < Ideal.absNorm place from HeightOneSpectrum.one_lt_absNorm v)
  have hlog {x : ℝ} (hx : 1 < x) : 0 < Real.logb 2 x :=
    div_pos (Real.log_pos hx) (Real.log_pos (by norm_num))
  have hC := div_pos (hlog hv)
    (show 0 < (Module.finrank ℚ Base : ℝ) by exact_mod_cast Module.finrank_pos)
  filter_upwards [station_floor paper hα ha (hlog hp) hC (max c 0 + 2),
    station_arch_cost paper k 1 e B c] with idx hf ha'
  obtain ⟨n,hn,hgain⟩ := hf
  rw [← mul_div_assoc] at hgain
  intro q
  refine ⟨n, ?_⟩
  intro F X Y _ _ _ fw hfield height hh t ht D hD hcost A hA
  obtain ⟨d,hd,hd0,hs,hav⟩ := wordSmallDenominator (centeredDiscCover_of_fw fw) D hD
  refine ⟨d, hd, hd0, ?_⟩
  intro z mult den exp
  have hz : z ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr hd0
  obtain ⟨hden,hheight⟩ := station_prime_power F p place n height (hn.trans hh)
  refine ⟨hden, hheight, pow_ne_zero _ hz, ?_, ?_, station_path_cancel t A z hz, hs⟩
  · have har := ha' (F := F) ((μ idx : ℝ) * smoothR (μ idx)^c)
      (by simpa using hfield) le_rfl
    rw [Nat.cast_pow] at har
    have hmul := mul_le_mul (hav.trans hcost) ht (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (smoothR_pos _).le _))
    unfold exp mult z q
    rw [station_disc_cost p place (NeZero.ne place) _ (receive_places_maximal F place) rfl
      (receive_places_ne_bot F place) _ n]
    simp only [map_pow, norm_pow, Real.logb_pow, ← Finset.mul_sum]
    rw [mul_div_assoc (t : ℝ)]
    linarith only [har, hgain, hmul]
  · intro m i j
    obtain ⟨b,hb⟩ := hA i j d hd
    change algebraMap (𝓞 F) F d * A i j ∈ Q484.Upper.nodeRing F m
    rw [hb]
    exact Q484.Upper.nodeRing_mem F m b

set_option maxHeartbeats 2400000 in
theorem eventual_endpoint_multiplier {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {μ Δ : ℕ → ℕ} (paper : PaperScale μ Δ) {α a : ℝ} (hα : 0 < α) (ha : α < a)
    (k e : ℕ) (B c : ℝ) :
    ∀ᶠ idx in atTop,
      let q := upperQ α (μ idx) (Δ idx)
      ∃ n : ℕ, ∀ {F State : Type} [Field F] [NumberField F] [Algebra Base F] [Fintype State] [DecidableEq State],
      complexBallApproximation F →
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * (μ idx : ℝ)^e →
      ∀ (height : ℝ), precision ((a+α)/2) (μ idx) (Δ idx) / 3 ≤ height →
      ∀ (t : ℕ), (t : ℝ) ≤ (auxU k (μ idx) : ℝ)^100 →
      ∀ {h rows sizeN window : ℕ} (y : ℝ) (bits : ℕ) (E : Ideal (𝓞 F)), E ≠ ⊥ →
      ∀ (source : (Fin (rows*window) × Bool) → ℤ → Matrix State State F)
        (index : Fin (rows*window) × Bool → ℕ → ℤ)
        (w : Fin (rows*window) × Bool → ℕ → F)
        (offset : Fin (rows*window) × Bool → Matrix State State F)
        (out : Matrix (sliceEndpoint h rows sizeN window) State F)
        (input : Matrix State (sliceEndpoint h rows sizeN window) F),
      let J := Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}
      (∀ t k, IdealClears J (w t k)) →
      (∀ t i j, IdealClears (J^2) (offset t i j)) →
      (∀ i j, IdealClears J (out i j)) → (∀ i j, IdealClears J (input i j)) →
      (∀ t k, k ∈ waveIndices y → ∀ i j, IdealClears E (source t (index t k) i j)) →
      ((rows*window+2 : ℕ) : ℝ) * (2 * bits +
        Real.logb 2 (Ideal.absNorm E : ℝ) / (Module.finrank ℚ F : ℝ)) ≤
          (μ idx : ℝ) * smoothR (μ idx)^c →
      let D := (J^2 * E)^(rows*window+2)
      let ops := (fun t => ∑ k ∈ waveIndices y, w t k • source t (index t k)) + offset
      let A := sliceMatrix ops word out input
      ∃ d : 𝓞 F, d ∈ D ∧ d ≠ 0 ∧
      let z := algebraMap (𝓞 F) F d
      let mult := z ^ t
      let den := fun _ : ↥(primesOverFinset place (𝓞 F)) => (p : 𝓞 F)^n
      let exp := fun v : Ideal (𝓞 F) => place.ramificationIdx' v * n
      (∀ v, den v ∈ v.val ^ exp v.val) ∧
      (∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
        (algebraMap (𝓞 F) F (den v))‖ * (2 : ℝ)^height) ∧
      mult ≠ 0 ∧
      discCost (enlargedIdeal q (primesOverFinset place (𝓞 F)) exp) +
        (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ mult‖) / (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ) ∧
      (∀ m : Ideal (𝓞 F), ∀ i j, (z • A) i j ∈ Q484.Upper.nodeRing F m) ∧
      (∀ (i : Fin t → sliceWords rows window × sliceEndpoint h rows sizeN window) (j : Fin t → sliceEndpoint h rows sizeN window), mult⁻¹ * pathTensor (z • A) i j = pathTensor A i j) ∧
      (∀ σ : F →ₐ[ℚ] ℂ, ‖σ z‖ ≤ 3 * (2 : ℝ) ^
        discCost (D : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) := by
  filter_upwards [eventual_station_multiplier p place paper hα ha k e B (max c 0 + 4),
    station_ideal_budget paper 1 e B c] with idx hsel hbudget
  obtain ⟨n, hn⟩ := hsel
  intro q
  refine ⟨n, ?_⟩
  intro F State _ _ _ _ _ fw hfield height hh t ht h rows sizeN window y bits E hE
    source index w offset out input J hw hoff hout hi hs hb D ops A
  obtain ⟨hD,hclear⟩ := stationEndpointIdeal y bits E hE source index w offset out input
    hw hoff hout hi hs
  have hc := hbudget bits rows window E hE (by simpa using hfield) hb
  exact hn fw hfield height hh t ht D hD hc A hclear

end Q484.HeightGrid

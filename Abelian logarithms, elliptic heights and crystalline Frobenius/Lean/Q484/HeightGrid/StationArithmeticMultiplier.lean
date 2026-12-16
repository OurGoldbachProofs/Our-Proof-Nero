import Q484.HeightGrid.StationGridMultiplier
import Q484.HeightGrid.OrbitEndpoint

namespace Q484.HeightGrid
open NumberField IsDedekindDomain Filter Q484.Scales Q484.Smooth Q484.Quant
open Q484.Criterion Q484.Readout Q484.Division Q484.Local Q484.Tensor Q484.MovingCompare
open Q484.Upper
open scoped Classical

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

theorem arithmetic_field_budget {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra L F] [IsScalarTower ℚ L F] [FiniteDimensional L F]
    [IsGalois L F] [Fintype (F ≃ₐ[L] F)] {event : (F ≃ₐ[L] F) → Prop}
    {u m e : ℕ} {W P : ℝ} (v : ArithmeticInput event u m e W P) :
    (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ 2 * (m : ℝ)^e := by
  have hf : (Module.finrank ℚ F : ℝ) ≤ (m : ℝ)^e := by exact_mod_cast v.hK
  have hp : 0 < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hd : Q484.Division.rootDiscr F ≤ (m : ℝ)^e := by
    refine (Real.rpow_le_rpow (abs_nonneg _) v.hdisc
      (by positivity : 0 ≤ 1 / (Module.finrank ℚ F : ℝ))).trans_eq ?_
    rw [← Real.rpow_natCast ((m : ℝ)^e),
      ← Real.rpow_mul (by positivity : 0 ≤ (m : ℝ)^e), mul_one_div_cancel hp.ne',
      Real.rpow_one]
  linarith

theorem eventual_arithmetic_multiplier {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {μ Δ : ℕ → ℕ} (paper : PaperScale μ Δ) {α a : ℝ} (hα : 0 < α) (ha : α < a)
    (k e : ℕ) (c : ℝ) :
    ∀ᶠ idx in atTop,
      let q := upperQ α (μ idx) (Δ idx)
      let u := auxU k (μ idx)
      ∃ n : ℕ, ∀ {F L : Type} [Field F] [NumberField F] [Algebra Base F]
      [Field L] [NumberField L] [Algebra L F] [IsScalarTower ℚ L F] [FiniteDimensional L F]
      [IsGalois L F] [Fintype (F ≃ₐ[L] F)] {event : (F ≃ₐ[L] F) → Prop} {W P : ℝ}
      (v : ArithmeticInput event u (μ idx) e W P),
      complexBallApproximation F → W ≤ (μ idx : ℝ) * smoothR (μ idx)^c →
      ∀ (height : ℝ), precision ((a+α)/2) (μ idx) (Δ idx) / 3 ≤ height →
      ∀ (t : ℕ), (t : ℝ) ≤ (u : ℝ)^100 →
      ∀ (ops : (Fin (v.n*v.l) × Bool) → Matrix v.X v.X F)
        (out : Matrix (sliceEndpoint v.H v.n v.N₀ v.l) v.X F)
        (input : Matrix v.X (sliceEndpoint v.H v.n v.N₀ v.l) F)
        (G : GridInput v.τ (sliceK ops word out input ∘
          Q484.Upper.gridIndex (reverseBitsEquiv (v.n*v.l)) v.dataEquiv) u W),
      let A := sliceMatrix ops word out input
      ∃ d : 𝓞 F, d ∈ G.G ∧ d ≠ 0 ∧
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
      (∀ (i : Fin t → sliceWords v.n v.l × sliceEndpoint v.H v.n v.N₀ v.l)
        (j : Fin t → sliceEndpoint v.H v.n v.N₀ v.l),
        mult⁻¹ * pathTensor (z • A) i j = pathTensor A i j) ∧
      (∀ σ : F →ₐ[ℚ] ℂ, ‖σ z‖ ≤ (2 : ℝ)^((μ idx : ℝ) * smoothR (μ idx)^(max c 0 + 4))) := by
  filter_upwards [eventual_grid_multiplier p place paper hα ha k e 2 c,
    grid_disc_budget paper k e 2 c] with idx hsel hbudget
  obtain ⟨n, hn⟩ := hsel
  intro q u
  refine ⟨n, ?_⟩
  intro F L _ _ _ _ _ _ _ _ _ _ event W P v fw hw height hh t ht ops out input G A
  have hs : v.n * v.l ≤ u := (Nat.le_succ _).trans v.hn
  have hf := arithmetic_field_budget v
  obtain ⟨d, hd, hd0, hden, hheight, hmult, hc, hint, hcancel, harch⟩ :=
    hn fw hf height hh t ht ops out input (reverseBitsEquiv (v.n*v.l)) v.dataEquiv G hs hw
  exact ⟨d, hd, hd0, hden, hheight, hmult, hc, hint, hcancel,
    grid_multiplier_arch G.G _ _ (hbudget G hf hs hw) harch⟩

end Q484.HeightGrid

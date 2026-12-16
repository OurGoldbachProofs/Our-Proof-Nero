import Q484.HeightGrid.StationMultiplier
import Q484.MovingCompare.Grid
import Q484.Upper.GridIndex

namespace Q484.HeightGrid
open NumberField IsDedekindDomain Filter Q484.Scales Q484.Smooth Q484.Quant
open Q484.Criterion Q484.Readout Q484.Division Q484.Local Q484.Tensor Q484.MovingCompare
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem grid_disc_budget {μ Δ : ℕ → ℕ} (paper : PaperScale μ Δ)
    (k e : ℕ) (B c : ℝ) :
    ∀ᶠ idx in atTop, ∀ {F : Type} [Field F] [NumberField F]
      {τ : F →ₐ[ℚ] ℂ} {s d u : ℕ} {base : Q484.Upper.Entry s d → F} {W : ℝ}
      (G : GridInput τ base u W),
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * (μ idx : ℝ)^e →
      s ≤ auxU k (μ idx) → W ≤ (μ idx : ℝ) * smoothR (μ idx)^c →
      discCost (G.G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) + Real.logb 2 3 ≤
        (μ idx : ℝ) * smoothR (μ idx)^(max c 0 + 4) := by
  filter_upwards [station_arch_cost paper k 1 e B c,
    (tendsto_natCast_atTop_atTop.comp paper.m_top).eventually (eventually_ge_atTop (Real.logb 2 3)),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop 6),
    (paper.U_R k 1 zero_lt_one).def (show (0:ℝ) < 1 by norm_num)]
      with idx harch hm hr hu
  intro F _ _ τ s d u base W G hf hs hw
  have hr6 : 6 ≤ smoothR (μ idx) := hr
  have hr1 : 1 ≤ smoothR (μ idx) := by linarith
  have hr0 := smoothR_pos (μ idx)
  rw [one_mul, Real.rpow_one, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hr0] at hu
  have hs' : (s : ℝ) ≤ smoothR (μ idx) := (Nat.cast_le.mpr hs).trans hu
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbits := mul_le_mul_of_nonneg_right G.hbits hl.le
  have hg : normalizedLogNorm G.G / Real.log 2 ≤ (2 + 3 * (s : ℝ)) * W := by
    rw [div_le_iff₀ hl, G.hlog]
    have h := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hbits (by norm_num : (0:ℝ) ≤ 2)) G.hn)
      (Nat.cast_nonneg (α := ℝ) s)
    linarith only [h, hbits]
  have hw' : W ≤ (μ idx : ℝ) * smoothR (μ idx)^(max c 0) :=
    hw.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr1 (le_max_left _ _)) (Nat.cast_nonneg _))
  have he : 2 + 3 * (s : ℝ) ≤ smoothR (μ idx)^2 := by nlinarith
  have hG := hg.trans (mul_le_mul he hw' ((Nat.cast_nonneg _).trans G.hbits) (sq_nonneg _))
  have hfield := harch (F := F) 0 (by simpa using hf) (by positivity)
  rw [zero_mul, add_zero] at hfield
  have hlog : Real.logb 2 3 ≤ (μ idx : ℝ) * smoothR (μ idx)^(max c 0 + 2) :=
    le_trans hm (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_rpow hr1 (by linarith [le_max_right c (0 : ℝ)])))
  have heq : discCost (G.G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      Real.logb 2 (Module.finrank ℚ F : ℝ) +
        Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
        normalizedLogNorm G.G / Real.log 2 := by
    rw [discCost, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast, add_div, ← add_assoc]
    unfold normalizedLogNorm Real.logb
    ring
  rw [heq]
  have hG' : normalizedLogNorm G.G / Real.log 2 ≤
      (μ idx : ℝ) * smoothR (μ idx)^(max c 0 + 2) := by
    rw [Real.rpow_add hr0, Real.rpow_two, ← mul_assoc, mul_comm]
    exact hG
  refine (add_le_add (add_le_add hfield hG') hlog).trans ?_
  rw [show max c 0 + 4 = (max c 0 + 2) + 2 by ring, Real.rpow_add hr0 (max c 0 + 2) 2,
    Real.rpow_two, ← mul_assoc]
  have hsq : (3 : ℝ) ≤ smoothR (μ idx)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hsq
    (by positivity : 0 ≤ (μ idx : ℝ) * smoothR (μ idx)^(max c 0 + 2))]

theorem grid_multiplier_arch {F : Type} [Field F] [NumberField F]
    (D : Ideal (𝓞 F)) (z : F) (budget : ℝ)
    (hc : discCost (D : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) +
      Real.logb 2 3 ≤ budget)
    (hs : ∀ σ : F →ₐ[ℚ] ℂ, ‖σ z‖ ≤ 3 * (2 : ℝ) ^
      discCost (D : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) :
    ∀ σ : F →ₐ[ℚ] ℂ, ‖σ z‖ ≤ (2 : ℝ)^budget := by
  intro σ
  refine (hs σ).trans (le_trans ?_ (Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ) ≤ 2) hc))
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      (by norm_num : (0 : ℝ) < 3), mul_comm]

theorem eventual_grid_multiplier {Base : Type} [Field Base] [NumberField Base]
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
      ∀ {h rows sizeN window d u : ℕ} {τ : F →ₐ[ℚ] ℂ} {W : ℝ}
        (ops : (Fin (rows*window) × Bool) → Matrix State State F)
        (out : Matrix (sliceEndpoint h rows sizeN window) State F)
        (input : Matrix State (sliceEndpoint h rows sizeN window) F)
        (w : (Fin (rows*window) → Fin 2) ≃ sliceWords rows window)
        (data : Fin d ≃ sliceData h rows sizeN window)
        (G : GridInput τ (sliceK ops word out input ∘ Q484.Upper.gridIndex w data) u W),
      rows * window ≤ auxU k (μ idx) → W ≤ (μ idx : ℝ) * smoothR (μ idx)^c →
      let D := G.G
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
    grid_disc_budget paper k e B c] with idx hsel hbudget
  obtain ⟨n, hn⟩ := hsel
  intro q
  refine ⟨n, ?_⟩
  intro F State _ _ _ _ _ fw hfield height hh t ht h rows sizeN window d u τ W
    ops out input w data G hs hw D A
  refine hn fw hfield height hh t ht D G.ne (hbudget G hfield hs hw) A ?_
  intro i j
  have hc := G.clears ((Q484.Upper.gridIndex w data).symm (i.1,i.2,j))
  rw [Function.comp_apply, Equiv.apply_symm_apply] at hc
  unfold A
  rw [sliceMatrix_sliceK]
  exact hc

end Q484.HeightGrid

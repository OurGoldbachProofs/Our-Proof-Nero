import Q484.Quant.StationJointGrid
import Q484.Quant.StationActualScale
import Q484.Quant.StationSupportCost
import Q484.Quant.StationMassScale
import Q484.Quant.StationDegreeScale
import Q484.Division.MarkedAbove

namespace Q484.Quant
open NumberField IsDedekindDomain Q484.Criterion Q484.Readout Q484.Division Q484.Local Q484.Smooth
open Q484.Scales Q484.Tensor Q484.Main Q484.Stopping Q484.Upper Filter Real
open scoped Classical NumberField

theorem station_wave_length {m D : ℕ → ℕ} (h : PaperScale m D) (k p : ℕ) :
    ∀ᶠ i in atTop, 106 + 8 * Real.log p ≤ smoothR (m i) ∧
      ∀ b : ℕ, b ≤ auxU k (m i) → ((b+2 : ℕ) : ℝ) ≤ smoothR (m i) := by
  filter_upwards [(smooth_top.comp h.m_top).eventually (eventually_ge_atTop (106 + 8 * Real.log p)),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 4),
    (h.U_R k 1 zero_lt_one).def (show (0:ℝ) < 1/2 by norm_num)] with i hp hR hu
  refine ⟨hp, fun b hb => ?_⟩
  have hU : (auxU k (m i) : ℝ) ≤ 1/2 * smoothR (m i) := by
    simpa only [Real.norm_eq_abs, Real.rpow_one, abs_of_pos (smoothR_pos _),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hu
  have hb' := (Nat.cast_le (α := ℝ)).mpr hb
  change 4 ≤ smoothR (m i) at hR
  push_cast
  linarith only [hb', hU, hR]

local instance primeSpanMaximal (p : ℕ) [hp : Fact p.Prime] :
    (Ideal.span {(p : ℤ)}).IsMaximal := intPrime_isMaximal hp.out

theorem station_common {Base : Type} [Field Base] [NumberField Base]
    {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
    {k : ℕ} (τ : ℂ) (U₀ : Matrix ι ι ℂ) (x : ι → K)
    (anchor : ℕ → ι → ℤ) (f : ℕ → MvPolynomial ι ℚ) (Φ : ℕ → PowerSpace ι k →L[ℂ] ℂ)
    (p : ℕ) [hp : Fact p.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {m D : ℕ → ℕ} (h : PaperScale m D) (hk : 0 < k)
    {θ a : ℝ} (ha : 0 < a) (ht : 0 < θ) (ht' : θ < 1) (l e d : ℕ) (B c : ℝ)
    {C₀ B₁ C₁ D₁ : ℝ} (hC : 0 ≤ C₀) (hB₁ : C₀ + 3 ≤ B₁)
    (hc₁ : 0 ≤ C₁) (hd : B₁+C₁+3 < D₁)
    {good : ℕ → Prop} (hg : ∃ᶠ i in atTop, good i) :
    let α := θ*a/2
    ∃ᶠ i in atTop, good i ∧
      let P := precision ((a+α)/2) (m i) (D i)
      let q := upperQ α (m i) (D i)
      let U := auxU k (m i)
      let copies := U^100
      let γ := (sqrt (1 + 4 * (((U:ℝ)^20)⁻¹)^2) - 1) / 2
      (106 + 8 * Real.log p ≤ smoothR (m i) ∧
        ∀ b : ℕ, b ≤ U → ((b+2 : ℕ) : ℝ) ≤ smoothR (m i)) ∧
      (∀ n g : ℕ, n ≤ 2^U → g ≤ m i^d →
        Real.log (((n : ℝ)+1) * ((g : ℝ)+1)^Fintype.card ι) ≤ m i) ∧
      (1 ≤ (m i:ℝ) ∧ (m i:ℝ) ≤ P ∧
        ∀ (bits : ℕ) (mass : ℝ), (bits:ℝ) ≤ mass →
          2*mass ≤ (m i:ℝ) * smoothR (m i)^c → (bits:ℝ) ≤ P) ∧
      (2 ≤ smoothR (m i) ∧
        ∀ b g : ℕ, ((b+2 : ℕ):ℝ) ≤ smoothR (m i) →
        (g:ℝ) ≤ m i * smoothR (m i)^(C₀-2) →
        ((b+2)*g : ℕ) ≤ m i ^ 2 ∧
        (((b+2)*g : ℕ):ℝ) ≤ m i * smoothR (m i)^C₀) ∧
      StationAtScale (ι := ι) (K := K) k p l e d (m i) U copies B C₀ B₁ C₁ D₁ γ
        ((U:ℝ)^100)⁻¹ P (smoothR (m i)) q ((2:ℝ)^(-((U:ℝ)^380))) ∧
      ∀ {F Row Drow : Type} [Field F] [NumberField F] [Algebra Base F]
        [AddCommGroup Row] [Nonempty Row] [Fintype Row] [DecidableEq Row]
        [Fintype Drow] [DecidableEq Drow] [Nonempty Drow]
        {C : Type} [NormedField C] [CompleteSpace C] [Algebra Base C],
      JointGridAt (F := F) (Row := Row) (Drow := Drow) (C := C) τ U₀ (anchor i) (f i) x (Φ i) p place
        B c P l e q U copies (m i) := by
  intro α
  have hp₀ : Ideal.span {(p : ℤ)} ≠ ⊥ := by simp [hp.out.ne_zero]
  have hs := station_actual_scale (ι := ι) (K := K) h hk ha ht ht' hC B l p hp₀ d e hB₁ hc₁ hd
  have hj := station_joint_grid (order := k) τ U₀ x p place h hk ha ht ht' l e B c
  apply hg.and_eventually
  filter_upwards [station_wave_length h k p, station_support_cost h hk d (Fintype.card ι),
    station_mass_scale h (show 0 < (a+α)/2 by unfold α; positivity) c,
    station_degree_scale h (C₀-2), hs, hj] with i hl hc hm hdeg hi hgrid
  rw [sub_add_cancel] at hdeg
  exact ⟨hl, hc, hm, hdeg, hi, hgrid (anchor i) (f i) (Φ i)⟩

end Q484.Quant

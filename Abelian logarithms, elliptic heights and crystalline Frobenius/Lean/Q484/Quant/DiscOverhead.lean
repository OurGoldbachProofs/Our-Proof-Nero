import Q484.Criterion.PairedModel
import Q484.Scales.CriterionBudget
import Q484.MovingCompare.CostProfile
import Q484.Spectral.GeometricCost

namespace Q484.Quant
open Q484.Criterion Q484.Scales Q484.MovingCompare Q484.Spectral Filter Real

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem paired_card_polynomial {m r d p q e : ℕ} {T : Type} [Fintype T]
    (hm : 2 ≤ m) (hr : r ≤ m^p) (hd : d ≤ m^q) (ht : Fintype.card T ≤ m^e) :
    Fintype.card (PairedIndex r d T) ≤ m^(1 + (1+p+q+1+e)) := by
  have hx : 2*r*d ≤ m^(1+p+q) := by
    rw [pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul hm hr) hd
  have hy := Nat.mul_le_mul (grid_degree_succ hm hx) ht
  simp only [PairedIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    ← two_mul]
  rw [pow_add m 1, pow_one, pow_add m (1+p+q+1)]
  exact Nat.mul_le_mul hm hy

theorem paired_overhead {r d U : ℕ} {T : Type} [Fintype T] [Nonempty T]
    (hc : Fintype.card (PairedIndex r d T) ≤ 2^U)
    {diam : ℝ} (hd : 0 ≤ diam) (hu : diam ≤ U) :
    diam * (log (Fintype.card (PairedIndex r d T)) / log 2) ≤ (U : ℝ)^2 := by
  have hp : 0 < (Fintype.card (PairedIndex r d T) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have h := Real.log_le_log hp (show (Fintype.card (PairedIndex r d T) : ℝ) ≤
    (2 : ℝ)^U by exact_mod_cast hc)
  rw [Real.log_pow] at h
  have hl := (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr h
  rw [sq]
  exact (mul_le_mul_of_nonneg_left hl hd).trans
    (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))

theorem disc_path_budget {U delta : ℝ} (hu : 8 ≤ U) (hd : delta ≤ U) :
    1 + delta * (log 3 / log 2) + U^2 <
      U^100 * ((sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2) / 2 := by
  have h1 : 1 ≤ U := by linarith
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hr : log 3 / log 2 ≤ 2 := by
    apply (div_le_iff₀ h2).mpr
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2^2)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hl := mul_le_mul hd hr (div_nonneg (Real.log_nonneg (by norm_num)) h2.le)
    (zero_le_one.trans h1)
  apply lt_of_lt_of_le _ (pathSaving U (U^100) _ h1 le_rfl rfl)
  have h4 : 64 * U^2 ≤ U^60 := by
    calc
      _ ≤ U^2 * U^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg U)
      _ = U^(2+2 : ℕ) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  nlinarith only [h4, hl, hu, sq_nonneg (U-1)]

/-- One choice of scales works for every family of polynomially many
terms, with independent polynomial bounds on radix and network degree. -/
theorem disc_overhead {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℝ) (p q e : ℕ) :
    ∀ᶠ i in atTop,
      let U := (auxU k (m i) : ℝ)
      let γ := (sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2
      let ε := (U^100)⁻¹
      CostProfile U ((m i : ℝ) * smoothR (m i)^C) (upperQ a (m i) (D i))
        (precision a (m i) (D i)) ((D i : ℝ)^(-a)) ∧
      ∀ (n r d : ℕ) (T : Type) [Fintype T] [Nonempty T] (diam delta : ℝ),
        (n : ℝ) ≤ U → r ≤ m i ^ p → d ≤ m i ^ q → Fintype.card T ≤ m i ^ e →
        0 ≤ diam → diam ≤ U → delta ≤ U →
        0 ≤ γ ∧ ε + (1 + 2 * γ) * ε + 4 * γ * (U^3)⁻¹ * n ≤ γ / 2 ∧
        diam * (log (Fintype.card (PairedIndex r d T)) / log 2) ≤ U^2 ∧
        1 + delta * (log 3 / log 2) + U^2 < ((auxU k (m i) ^ 100 : ℕ) : ℝ) * γ / 2 := by
  filter_upwards [moving_cost_profile h hk ha C, h.m_top.eventually (eventually_ge_atTop 2),
    h.m_top.eventually (grid_size hk (1 + (1+p+q+1+e)))] with i hc hm hs
  intro U γ ε
  refine ⟨hc, ?_⟩
  intro n r d T _ _ diam delta hn hr hd ht hdiam hdu hdelta
  obtain ⟨hg, hslack⟩ := stationSlack hc.hu hn (γ := γ) rfl
  refine ⟨hg, hslack, paired_overhead ((paired_card_polynomial hm hr hd ht).trans hs)
    hdiam hdu, ?_⟩
  rw [Nat.cast_pow]
  exact disc_path_budget hc.hu hdelta

/-- In the planar placement both geometric factors are bounded by the
path length. This gives the linear overhead used in the manuscript. -/
theorem disc_linear_overhead {U r d : ℕ} {T : Type} [Fintype T] [Nonempty T]
    (hu : 8 ≤ (U : ℝ))
    (hc : Fintype.card (PairedIndex r d T) ≤ 2^U)
    {diam delta γ : ℝ} (hg : γ = (sqrt (1 + 4 * (((U : ℝ)^20)⁻¹)^2) - 1) / 2)
    (hd : 0 ≤ diam) (hdiam : diam ≤ 1 + 2 * γ) (hdelta : delta ≤ 1 + 2 * γ) :
    diam * (log (Fintype.card (PairedIndex r d T)) / log 2) ≤ 3 * U ∧
    1 + delta * (log 3 / log 2) + 3 * U < ((U^100 : ℕ) : ℝ) * γ / 2 := by
  have h1 : 1 ≤ (U : ℝ) := by linarith
  have hi : (((U : ℝ)^20)⁻¹)^2 ≤ 1 := by
    rw [inv_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ h1))
  have htop : γ ≤ 1 := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 + 4 * (((U : ℝ)^20)⁻¹)^2 by positivity)
    rw [hg]
    nlinarith only [hs, hi]
  constructor
  · have hp : 0 < (Fintype.card (PairedIndex r d T) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have h := Real.log_le_log hp (show (Fintype.card (PairedIndex r d T) : ℝ) ≤
      (2 : ℝ)^U by exact_mod_cast hc)
    rw [Real.log_pow] at h
    have hl := (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr h
    exact (mul_le_mul_of_nonneg_left hl hd).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hdiam, htop]) (Nat.cast_nonneg _))
  · rw [Nat.cast_pow, hg]
    have hsq : 3 * (U : ℝ) ≤ (U : ℝ)^2 := by nlinarith only [hu]
    exact lt_of_le_of_lt (add_le_add le_rfl hsq)
      (disc_path_budget (delta := delta) hu (by linarith))

end Q484.Quant

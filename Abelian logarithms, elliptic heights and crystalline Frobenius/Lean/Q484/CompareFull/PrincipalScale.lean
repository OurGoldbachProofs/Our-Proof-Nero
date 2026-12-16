import Q484.Scales.TensorBudget
import Q484.MovingCompare.RankFamily
import Q484.MovingCompare.OrbitWaveScale

namespace Q484.CompareFull
open Q484.Scales Q484.Smooth Q484.MovingCompare Filter
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

/-- A single threshold for all principal words and rounding precisions. -/
theorem principalScale {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let N := (m i)^k
      let s := gridS k (m i)
      let x := gridY (m i)
      ∀ {H n : ℕ} {I F Y : Type} [Fintype I] [Fintype F] [DecidableEq F]
        [Fintype Y] [DecidableEq Y],
        (I ≃ Fin H × Y) → ((Fin n → Fin N) ↪ F) →
        ∀ {A : Matrix Y F ℂ} {D' : Matrix F Y ℂ}, D'*A = 1 →
        0 < H → 0 < n → Fintype.card I ≤ 2^(U/2) →
        ∀ (E₀ A₀ : ℕ) {B : ℝ}, B ≤ 2^A₀ →
        let M := gridM U E₀
        let P := gridP U E₀
        let δ := 1 / (2:ℝ)^(P+U+2)
        let ρ := (Fintype.card I:ℝ) / smoothR (m i)^10
        let r := coordinateRank H n N s x ρ
        let T := gridT U A₀
        let bits := gridBits U E₀ A₀
        ((waveIndices x).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B) ≤ 1 / 2^(P+1) ∧
        ((waveIndices x).card : ℝ) * (δ + B) ≤ 2^T ∧
        (∀ t : Fin (n*s) × Bool,
          H * ((8 * (1/x) * N + 4 * (2 : ℝ)^(waveBit t)) * (N : ℝ)^(n-1)) +
            (waveIndices x).card * ρ ≤ r) ∧
        r ≤ 2^U ∧ P+U+(2*U+2*M+T+1)+4 ≤ bits ∧
        1024 ≤ U ∧ U^400 ≤ 2*U+2*M+1 ∧ (2*U+2*M+1)*U^3 ≤ P ∧
        0 ≤ x ∧ (U:ℝ)^1203 ≤ x^3 ∧ r ≤ Fintype.card I/(2*U^500) ∧
        (r:ℝ) ≤ (Fintype.card I:ℝ) / gridZ (m i) := by
  have hk' : 0 < k := by omega
  filter_upwards [orbit_wave_scale scale hk, scale.coordinate_actual_rank hk',
    ((U_top hk').comp scale.m_top).eventually (eventually_ge_atTop 1024)]
    with i wave ranks hu
  intro U N s x H n I F Y _ _ _ _ _ e f A D' hda hH hn hd E₀ A₀ B hB M P δ ρ r T bits
  obtain ⟨hx,hx',hw⟩ := wave
  obtain ⟨hrank,hrd,hrZ,hr'⟩ := ranks e f hda hH hn hd
  have hu' : 1024 ≤ U := hu
  have hu₀ : 1 ≤ U := by omega
  have hw' : ((waveIndices x).card : ℝ) ≤ (2:ℝ)^U := by exact_mod_cast hw
  have hb : P + U + A₀ + 3 ≤ bits := by
    unfold bits gridBits gridT P
    omega
  obtain ⟨hsmall,hsize⟩ := grid_rounding (Nat.cast_nonneg _) hw' hB
    (show δ ≤ 1 / (2:ℝ)^(P+U+2) from le_rfl) hb
  have hm : U^400 ≤ 2*U+2*M+1 := by
    unfold M gridM
    omega
  exact ⟨hsmall,hsize,hrank,hrd,le_rfl,hu,hm,le_rfl,hx,hx',rank_to_nat (u := U) hu₀ hr',hrZ⟩

/-- The exceptional rank is negligible at every fixed power of the grid parameter. -/
theorem principalRankPower {m D : ℕ → ℕ} (scale : PaperScale m D) (k p : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ r d : ℕ, (r:ℝ) ≤ (d:ℝ) / gridZ (m i) →
      (r:ℝ) * (auxU k (m i):ℝ)^p ≤ ε * (d:ℝ) := by
  filter_upwards [(scale.U_R k (p:ℝ) (show (0:ℝ) < 1/4 by norm_num)).def hε]
    with i hs
  have hp := smoothR_pos (m i)
  simp only [Real.rpow_natCast, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) (auxU k (m i))) p),
    abs_of_nonneg (Real.rpow_nonneg hp.le (1/4:ℝ))] at hs
  intro r d hr
  have hz : 0 < gridZ (m i) := Real.rpow_pos_of_pos hp _
  calc
    _ ≤ (r:ℝ) * (ε * gridZ (m i)) := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg r)
    _ = ε * ((r:ℝ) * gridZ (m i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hz).mp hr) hε.le

end Q484.CompareFull

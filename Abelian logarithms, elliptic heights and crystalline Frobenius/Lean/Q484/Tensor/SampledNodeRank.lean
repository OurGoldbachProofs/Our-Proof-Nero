import Q484.Scales.CoordinateGrid
import Q484.Scales.CoordinateActualRank
import Q484.Scales.CoordinateRatio
import Q484.Stopping.JointGridInput

namespace Q484.Tensor
open Q484.Stopping
open Filter Q484.Scales Q484.Smooth
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

theorem sampledGridZ {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ) :
    ∀ᶠ i in atTop, 8*(auxU k (m i):ℝ)^500 ≤ gridZ (m i) := by
  have he := (h.U_R k ((500:ℕ):ℝ) (show (0:ℝ) < 1/4 by norm_num)).def
    (show (0:ℝ) < 1/8 by norm_num)
  filter_upwards [he] with i hi
  have hp := smoothR_pos (m i)
  simp only [Real.rpow_natCast, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) (auxU k (m i))) 500),
    abs_of_nonneg (Real.rpow_nonneg hp.le (1/4:ℝ))] at hi
  unfold gridZ
  linarith

theorem sampledNodeRank {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let N := (m i)^k
      let s := gridS k (m i)
      let x := gridY (m i)
      ∀ [NeZero N] {H n : ℕ} {X κ R : Type} [Fintype X] [Fintype κ] [DecidableEq κ]
        [Fintype R] [DecidableEq R] (S : AddSubgroup (κ → ZMod N)) [Fintype S]
        (v : κ → ℂ), sampledBounds v (m i) k N S →
        (X ≃ Fin H × (R → Fin (m i) × Multiplicative S)) → (Fin n ↪ R × κ) →
        0 < H → 0 < n → Fintype.card X ≤ 2^(U/2) →
        let d := (Fintype.card X:ℝ)
        let ρ := d / smoothR (m i)^10
        let r := coordinateRank H n N s x ρ
        (∀ t : Fin (n*s) × Bool, H * ((8*(1/x)*N+4*(2:ℝ)^(waveBit t)) *
          (N:ℝ)^(n-1)) + (waveIndices x).card * ρ ≤ r) ∧
        r ≤ 2^U ∧ r ≤ Fintype.card X / (8*U^500) ∧
        ∀ err : ℕ, 0 < Fintype.card X → (err:ℝ)/d ≤ (smoothR (m i)^18)⁻¹ →
          (((2^(s-1)*⌊x^3/2⌋₊:ℕ):ℝ) + k*((2:ℝ)^k*(k*(m i:ℝ)))) / N +
            k*(3*(2:ℝ)^k)*((err:ℝ)/d) ≤ ρ/d := by
  have hk' : 0 < k := by omega
  filter_upwards [sampledGridZ h k, h.coordinate_actual_rank hk', h.coordinate_ratio_grid hk,
    (h.coordinate_grid hk' (b := 1) zero_lt_one)] with i hz hi hr hu
  intro U N s x nz H n X κ R _ _ _ _ _ S _ v hs e key hH hn hX d ρ r
  obtain ⟨B,hB,_⟩ := joint_grid_input S v hs key
  obtain ⟨ha,hb,hz₀,_⟩ := hi e (jointFrequency key) hB hH hn hX
  refine ⟨ha,hb,?_,fun err => hr err (Fintype.card X)⟩
  have hu' : 1024 ≤ U := hu.1
  have hp : 0 < U := by omega
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 8*U^500)).mpr
  have hc : (r:ℝ) ≤ (Fintype.card X:ℝ) / (8*(U:ℝ)^500) :=
    hz₀.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hz)
  exact_mod_cast (le_div_iff₀ (by positivity : (0:ℝ) < 8*(U:ℝ)^500)).mp hc

end Q484.Tensor






import Q484.Scales.CoordinateDyadic
import Q484.Scales.CoordinateWave
import Q484.Scales.CoordinateCharge
import Q484.Scales.CoordinateInitial

namespace Q484.Scales
open Filter Q484.Smooth
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem PaperScale.coordinate_grid {m D : ℕ → ℕ} (h : PaperScale m D)
    {k b : ℕ} (hk : 0 < k) (hb : 0 < b) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let x := gridY (m i)
      let s := gridS k (m i)
      let n := k*(3*2^k)
      let m₁ := b * ⌈(X (m i))^3⌉₊^k
      let N := (m i)^k
      let R := smoothR (m i)
      1024 ≤ U ∧ 0 ≤ x ∧ (U:ℝ)^1203 ≤ x^3 ∧
      (waveIndices x).card ≤ 2^U ∧ n ≤ U ∧
      m₁*s+1 ≤ U ∧ 0 < m₁*s ∧ ((m₁*s:ℕ):ℝ) ≤ U ∧
      2^(s-1)*⌊x^3/2⌋₊ < N ∧ N^m₁ ≤ 2^U ∧
      ∀ size err fee : ℕ, (err:ℝ)*R^3 ≤ size → (fee:ℝ)*R^3 ≤ size →
        (waveIndices x).card*n*err ≤ size/(4*U^500) ∧
        (waveIndices x).card*n*fee ≤ size/(8*U^500) := by
  filter_upwards [h.coordinate_dyadic_varying hk hb, h.coordinate_gridY_rad hk,
    h.grid_scales hk, h.coordinate_charge_scale k, h.m_top.eventually (eventually_grid_wave_card hk),
    h.m_top.eventually (coordinate_half_varying hk (k*b)),
    h.m_top.eventually (eventually_ge_atTop 1)] with i hd hr hg hc hw he hm
  intro U x s n m₁ N R
  obtain ⟨hn,hnk,hs,hsU,_⟩ := hd
  obtain ⟨hu,hx,hR,_,_,_,hx'⟩ := hg
  rw [gridY_cube] at hR
  refine ⟨hu,hx,hx',hw.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self U 4)),
    hnk,hn,hs,hsU,hr,?_,fun _ _ _ herr hfee =>
      coordinate_charge_real (coordinate_grid_wave_card _ hR) hnk hc hR herr hfee⟩
  unfold N m₁
  rw [← pow_mul, ← mul_assoc]
  exact (Nat.pow_le_pow_right hm (Nat.mul_le_mul_left (k*b)
    (Nat.pow_le_pow_left (by omega) k))).trans
      (he.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self U 2)))

end Q484.Scales

import Q484.MovingCompare.GroupWindowBounds
import Q484.Scales.CoordinateInitial

namespace Q484.MovingCompare
open Filter Q484.Scales
set_option maxHeartbeats 1500000 in
theorem eventual_group_window {m D : ℕ → ℕ} (h : PaperScale m D) (k c C : ℕ) :
    ∀ᶠ i in atTop, let R := smoothR (m i)
    let u := auxU k (m i)
    let len := k * (3 * 2^k)
    ∀ (B : ℕ), (B:ℝ) ≤ m i*R^(C+101) →
    ∀ (T dim : ℕ) (aMax Hbudget : ℝ), (T:ℝ) ≤ 4*R^62 → dim ≤ 2^u →
    0 ≤ aMax → aMax ≤ m i*R^(C+101) → Hbudget ≤ m i*R^(C+101) →
    let extra := ((c + T*c + (T*c+1) : ℕ) : ℝ)
    let W := (m i:ℝ)*R^(C+130)
    0 ≤ extra ∧
    1 + c * (((T:ℝ)+1)^c * (((T:ℝ)+1)^c + 1)) ≤ (2:ℝ)^extra ∧
    ((dim:ℝ) * ((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) + 1)^len ≤ (2:ℝ)^W ∧
    (len:ℝ) * ((B + Hbudget + Real.log ((T.factorial:ℝ)^c) / Real.log 2 + extra) *
      Real.log 2) ≤ W * Real.log 2 := by
  have ht := smooth_top.comp h.m_top
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop 4), ht.eventually (eventually_ge_atTop (c:ℝ)),
    ht.eventually (eventually_ge_atTop ((k * (3 * 2^k):ℕ):ℝ)),
    h.coordinate_charge_scale k] with i hm hr hc hl hu
  intro R u len B hb T dim aMax Hbudget hT hd ha ha' hh
  change 4 ≤ R at hr
  have hU : (u:ℝ) ≤ R := by
    by_cases hz : u = 0
    · rw [hz,Nat.cast_zero]; linarith
    have h1 : (1:ℝ) ≤ u := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    have hpow := le_self_pow₀ h1 (by decide : (501:ℕ) ≠ 0)
    change 16*(u:ℝ)^501 ≤ R at hu
    linarith only [h1,hpow,hu]
  exact group_window_bounds T c u dim len B (m i) C aMax Hbudget R hm hr hT hc hU hl hd ha ha'
    hb hh

end Q484.MovingCompare

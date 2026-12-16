import Q484.TraceNext.TilePadding
import Q484.TraceNext.RealGridShape

namespace Q484.TraceNext
open Filter Q484.Scales Q484.Tensor Q484.TraceFull Asymptotics

/- The original real D determines the side lengths. Only the lower
bound on its logarithm is transferred from the integer scale. -/
set_option maxHeartbeats 1800000 in
theorem realGridPadding {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) (b : ℕ) (β : ℝ) :
    ∀ᶠ i in atTop, ∀ (Core A I X : Type) [Fintype Core] [Fintype A] [Fintype I] [Fintype X]
      (H m N s : ℕ), RealGridShape b (M i) (D i) k H m N s
        (Fintype.card A) (Fintype.card I) (Fintype.card Core) η β →
      Fintype.card X = H*N^m →
      Fintype.card X ≤ Fintype.card ((Core × A) × I) ∧
      ((Fintype.card ((Core × A) × I) - Fintype.card X:ℕ):ℝ) * smoothR (M i)^3 ≤
        Fintype.card ((Core × A) × I) := by
  have h := floor_scale hm hd hr hl
  obtain ⟨_,_,hsc⟩ := dimension_scales h hk hη b 8
  filter_upwards [hsc,floor_compare hd,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    (h.U_R k 1 one_pos).bound one_pos] with i hs hfloor hri hu
  intro Core A I X _ _ _ _ H m N s shape hX
  obtain ⟨_,_,_,hcore,_,_,n,w,x,t,v,hw,hwb,hx,ht,hv,hb,rfl,_,hmU,_,hi,ha⟩ := shape
  have hr' : 1 ≤ smoothR (M i) := hri
  have hd' : 1 ≤ D i := hfloor.1.trans hfloor.2.1
  have hu' : (auxU k (M i):ℝ) ≤ smoothR (M i) := by
    simpa only [Real.rpow_one,Real.norm_eq_abs,Nat.abs_cast,
      abs_of_pos (smoothR_pos _),one_mul] using hu
  have hn : (n:ℝ) ≤ smoothR (M i) := by
    have hnb : n ≤ b*n := Nat.le_mul_of_pos_left n (hw.trans_le hwb)
    exact (Nat.cast_le.mpr (hnb.trans hmU)).trans hu'
  obtain ⟨_,hq,hQ⟩ := gain_rectangle x n hw hx hd' ht hη.le hv hb
  rw [pow_mul] at hX
  refine tilePadding hr' hn hq hv ?_ hcore hX hi ha
  have hR := smoothR_pos (M i)
  apply (Real.log_le_log_iff (div_pos hq hv) (by positivity)).mp
  rw [Real.log_rpow (smoothR_pos _)]
  refine hQ.trans ?_
  have hs' : 8 * Real.log (smoothR (M i)) ≤
      (η / 2 * Real.log (⌊D i⌋₊ : ℝ) - b) / 2 - 1 := hs.1
  have hmono := mul_le_mul_of_nonneg_left (Real.log_le_log
    (zero_lt_one.trans_le hfloor.1) hfloor.2.1) (by positivity : 0 ≤ η/2)
  linarith only [hmono,hs',(Nat.cast_le.mpr hwb : (w:ℝ) ≤ b)]

end Q484.TraceNext


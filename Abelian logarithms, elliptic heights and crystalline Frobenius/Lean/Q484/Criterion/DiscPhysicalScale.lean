import Q484.Criterion.DiscYScale
import Q484.Criterion.DiscTensorScale
import Q484.Criterion.DiscScalar

namespace Q484.Criterion
open Q484.Scales Filter

theorem discPhysicalScale {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ)
    {a A c : ℝ} (ha : 0 < a) (hc : max A 0 + 2 ≤ c) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let P := precision a (m i) (D i)
      let R := smoothR (m i)
      let bound := (m i:ℝ)*R^c
      let Y := Fintype.card (Fin k × Fin ⌈X (m i)^3⌉₊)
      let N := k * (3 * 2^k)
      (U:ℝ) ≤ bound ∧ 0 ≤ P ∧ bound ≤ 10*P ∧
      (∀ n : ℕ, n+1 ≤ U →
        2*bound*((n:ℝ)+2)*(0+(0+1:ℝ)*(U^100:ℕ)+1) ≤ 29*P) ∧
      ∀ size : ℝ, 0 ≤ size → size ≤ (m i:ℝ)*R^A →
        (N:ℝ)*Y ≤ (2:ℝ)^P ∧
        ((U:ℝ) + size*((Y:ℝ)+1))*((N:ℝ)+1) ≤ 9*P ∧
        ((U:ℝ) + size*((Y:ℝ)+1))*N ≤ bound := by
  filter_upwards [discYScale h k,discTensorScale h k c ha,
    h.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually
      (eventually_ge_atTop (2*(((k * (3 * 2^k):ℕ):ℝ)+1))),
    (h.U_R k 1 zero_lt_one).def zero_lt_one] with i hy ht hm hn hu
  intro U P R bound Y N
  have hm' : (1:ℝ) ≤ m i := by exact_mod_cast hm
  have hn' : 2*((N:ℝ)+1) ≤ R := hn
  have hr : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hu' : (U:ℝ) ≤ R := by
    change ‖(U:ℝ)^(1:ℝ)‖ ≤ 1*‖R^(1:ℝ)‖ at hu
    simpa only [Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) U),
      abs_of_nonneg (zero_le_one.trans hr)] using hu
  have hub : (U:ℝ) ≤ bound := by
    refine hu'.trans (le_trans ?_ (le_mul_of_one_le_left
      (Real.rpow_nonneg (zero_le_one.trans hr) c) hm'))
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr
      (show (1:ℝ) ≤ c by linarith [le_max_right A 0])
  have hb : bound ≤ P := ht.1
  have hp := (Nat.cast_nonneg (α := ℝ) U).trans (hub.trans hb)
  exact ⟨hub,hp,by linarith,ht.2,fun _ hs hs' =>
    discScalar hm' hr (Nat.cast_nonneg U) hu' hy hn' hc hb hs hs'⟩

end Q484.Criterion

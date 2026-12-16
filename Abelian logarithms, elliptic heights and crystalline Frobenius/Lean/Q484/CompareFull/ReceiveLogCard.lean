import Q484.CompareFull.PrincipalNorm
import Q484.MovingCompare.Spaces
import Q484.Smooth.GlobalBoxesCard

namespace Q484.CompareFull
open Q484.Stopping Q484.Scales Q484.Smooth Q484.MovingCompare Filter
open scoped Classical
set_option maxHeartbeats 2200000

theorem receiveLogCard {M D : ℕ → ℕ} (scale : PaperScale M D)
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) :
    ∀ᶠ i in atTop,
    let m := M i
    let β := Fin ⌈X m^3⌉₊
    let N := m^k
    let P := (m:ℝ)*(D i:ℝ)^(2*exponent d k)
    ∀ [NeZero N] {G : Type} [Fintype G]
      (q : Fin k × β → G → Fin d → ZMod N), (∀ r, Function.Bijective (q r)) →
      Real.log (Fintype.card (JetIndex d (jetOrder m) × G) : ℝ) ≤ P := by
  have hlim := (((scale.R_D ((2:ℕ):ℝ) one_pos).trans (scale.D_m 1 one_pos)).const_mul_left
    (2*(d:ℝ))).bound one_pos
  filter_upwards [principalNorm scale (show 0 < k by omega) d 0, hlim,
    scale.m_top.eventually (eventually_gt_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1)] with i norm hsmall hm hD
  intro m β N P nz G fg q hq
  have hm₁ : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m from hm)
  have hD₁ : 1 ≤ (D i:ℝ) := by exact_mod_cast hD
  have hx : 0 < X m := div_pos (Real.log_pos hm₁) (Real.log_pos (by norm_num))
  let r : Fin k × β := (⟨0,by omega⟩, ⟨0,Nat.ceil_pos.mpr (by positivity)⟩)
  have hg : Fintype.card G = N^d := by
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
      Fintype.card_congr (Equiv.ofBijective (q r) (hq r))
  have hp : (m:ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow hD₁ (by unfold exponent; positivity : 0 ≤ 2*exponent d k))
  have hcost : 2*(d:ℝ)*smoothR m^2 ≤ (m:ℝ) := by
    simpa only [Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,one_mul,
      abs_of_nonneg (show 0 ≤ 2*(d:ℝ)*smoothR (M i)^2 by positivity),
      Nat.abs_cast] using hsmall
  obtain ⟨_,_,_,hbase,_⟩ := norm (B := 1) (b := 0) le_rfl
    (by simp) le_rfl (by simp)
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast hdim
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from NeZero.pos N)
  have hsum : (N:ℝ)+(N:ℝ)*jetOrder m ≤ Real.exp (smoothR m^2) := by
    rw [one_mul] at hbase
    exact (le_mul_of_one_le_left (by positivity) hd).trans
      ((le_add_of_nonneg_left zero_le_one).trans hbase)
  have hJ : (jetOrder m:ℝ) ≤ Real.exp (smoothR m^2) :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hN).trans
      ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hsum)
  have hN' : (N:ℝ) ≤ Real.exp (smoothR m^2) :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  have hc : (Fintype.card (JetIndex d (jetOrder m) × G):ℝ) ≤ Real.exp P := by
    rw [Fintype.card_prod,hg]
    refine (Nat.cast_le.mpr (Nat.mul_le_mul_right (N^d) (jetIndex_card_le_pow d (jetOrder m)))).trans ?_
    have hb := target_passive_card (n := 1) (d := d) (sq_nonneg _) hJ hN'
    rw [pow_one,Nat.cast_one,mul_one] at hb
    exact hb.trans (Real.exp_le_exp.mpr (hcost.trans hp))
  by_cases hz : Fintype.card (JetIndex d (jetOrder m) × G) = 0
  · rw [hz,Nat.cast_zero,Real.log_zero]
    exact (Nat.cast_nonneg _).trans hp
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).mpr hc

#print axioms receiveLogCard
end Q484.CompareFull


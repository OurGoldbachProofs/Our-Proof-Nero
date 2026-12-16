import Q484.MovingCompare.ProperScale
import Q484.MovingCompare.PassiveCard
import Q484.MovingCompare.SliceScale
namespace Q484.MovingCompare
open Q484.Scales Q484.Smooth Filter Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

noncomputable def passiveSize (m d k : ℕ) : ℕ :=
  let L := ⌈(X m)^3⌉₊
  let p := (1+d*L)^k-(d*L)^k
  let J' := ⌈(m:ℝ)*smoothR m^20⌉₊
  ((m^k)^d * Nat.choose (jetOrder m-1+d) d)^(k*L) *
    (m^k)^p * Nat.choose (J'-1+p) p

noncomputable def passiveConstant (k d b : ℕ) : ℝ :=
  2*((2*(k:ℝ)*d + 2*((1+d)^k:ℕ))*((k:ℝ)+4)) + b*21

theorem passive_growth {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ}
    (hk : 2 ≤ k) (d b : ℕ) :
    ∀ᶠ i in atTop,
      let L := ⌈(X (m i))^3⌉₊
      let H := passiveSize (m i) d k
      let s := gridS k (m i)
      ∀ a : ℕ, 0 < H →
      (Fin a ≃ sliceData H (b*L^k) (m i ^ k) s) →
      log a + log H ≤ passiveConstant k d b *
        ((L:ℝ)^(k-1)*X (m i) + (L:ℝ)^k*log (smoothR (m i))) := by
  filter_upwards [proper_scale scale k d,full_scale scale 1,
    scale.grid_dyadic (by omega : 0 < k), scale.m_top.eventually (eventually_ge_atTop 2)]
    with i hp hl hd hm
  intro L H s a hh e
  have hL : 1 ≤ L := by
    have ht : 0 < L^1 := hl.1
    rw [pow_one] at ht
    exact ht
  have hr := hl.2.2.2
  have hX : 0 ≤ X (m i) := by
    rw [X,Real.logb]
    exact div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ m i by omega)))
      (log_nonneg (by norm_num))
  have hH : log H ≤ (2*(k:ℝ)*d + 2*((1+d)^k:ℕ))*((k:ℝ)+4)*(L:ℝ)^(k-1)*X (m i) :=
    passive_card hk hL hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hR : 1 ≤ smoothR (m i) := by
    rw [← Real.exp_log (smoothR_pos _)]
    exact Real.one_le_exp_iff.mpr (zero_le_one.trans hr)
  have hq : 0 < m i ^ k / 2^s := by
    apply Nat.div_pos _ (by positivity)
    have h := (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 2^s)
      (one_le_pow₀ hR (n := 20))).trans hd.2
    exact_mod_cast h
  have ha := slice_log_card (b := b) (L := L) (k := k) (s := s) (R := smoothR (m i))
    (N := m i ^ k) (by simp only [s,gridS,Nat.cast_pow]) hr
    (pow_pos (show 0 < m i by omega) k) hh hq e
  have hg : 0 ≤ log (smoothR (m i)) := zero_le_one.trans hr
  unfold passiveConstant
  linarith only [ha,hH,show 0 ≤ (b:ℝ)*21*((L:ℝ)^(k-1)*X (m i)) by positivity,
    show 0 ≤ 2*((2*(k:ℝ)*d + 2*((1+d)^k:ℕ))*((k:ℝ)+4)) *
      ((L:ℝ)^k*log (smoothR (m i))) by positivity]

end Q484.MovingCompare


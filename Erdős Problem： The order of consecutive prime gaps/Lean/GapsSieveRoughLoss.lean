import GapsSieveRoughQuad
import GapsSieveRoughUnion
open Finset Filter
open scoped Classical
namespace Gaps.Sieve
noncomputable section

theorem rough_loss_of_quad (K : ℕ) {ε : ℝ} (he : 0 < ε)
    (hs : ∃ w : ℕ, ∀ᶠ N : ℕ in atTop, RoughQuad K N w) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 0.01 ∧ ∃ w : ℕ, ∀ A : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ (W b : ℕ) (H : Fin K → ℕ), (W:ℝ) ≤ (Real.log N)^A → Good w W N H →
    (∀ i, Nat.Coprime (b+H i) W) →
    (∑ n ∈ Ioc N (2*N), if (∃ i : Fin K, ∃ p : ℕ, p.Prime ∧ p ≤ ⌊(N:ℝ)^c⌋₊ ∧ p ∣ n + H i)
    then (if n ≡ b [MOD W] then raw W N H n else 0) else 0) ≤ ε * ((N:ℝ)/W * varB W N ^K) := by
  obtain ⟨w,hq⟩ := hs
  obtain ⟨c,hc,hu,hunion⟩ := rough_union K (roughConst K ^2 * 2 * 2^K) ε (by positivity) he
  refine ⟨c,hc,hu,w,?_⟩
  intro A
  have tend : Tendsto (fun N : ℕ => (N:ℝ)^(0.01:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.01)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hunion,hq,rough_mass_bound A,rough_scale_lower K A,eventually_gt_atTop 1,
    tend.eventually (eventually_ge_atTop (roughConst K ^2))] with N hU hQ hM hS hn hC
  intro W b H hW g cop
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hpN : (0:ℝ) < N := by linarith
  have posW := g.pos
  refine hU H (fun n => if n ≡ b [MOD W] then raw W N H n else 0) _
    (fun n => by unfold raw; split <;> positivity) (hS W posW hW) ?_
  intro i p hp hp'
  by_cases hw : p ∣ W
  · have h0 : ∀ n, (if p ∣ n + H i then (if n ≡ b [MOD W] then raw W N H n else 0) else 0) = 0 := by
      intro n
      split
      · next hn =>
        split
        · next h =>
          have hbp := ((h.add_right (H i)).dvd_iff hw).mp hn
          exact False.elim (hp.not_dvd_one ((cop i : Nat.gcd (b+H i) W = 1) ▸ Nat.dvd_gcd hbp hw))
        · rfl
      · rfl
    simp only [h0,sum_const_zero]
    have hB : 0 ≤ varB W N := by unfold varB; have := Real.log_natCast_nonneg N; positivity
    positivity
  apply le_trans (rough_quad_point hQ hp hw hn H g i b)
  have pl : (p:ℝ) ≤ N := (Nat.le_floor_iff (by positivity : 0 ≤ (N:ℝ)^c)).mp hp' |>.trans
    ((Real.rpow_le_rpow_of_exponent_le hN.le (show c ≤ 1 by linarith)).trans (by rw [Real.rpow_one]))
  have hL : 0 ≤ Real.log p / Real.log N := div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have hL' : Real.log p / Real.log N ≤ 1 :=
    (div_le_one (Real.log_pos hN)).mpr (Real.log_le_log (by exact_mod_cast hp.pos) pl)
  rw [mul_add,add_comm,mul_pow]
  apply add_le_add
  · have m0 : 0 ≤ mass (W*p) N := by unfold mass; positivity
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m0 (hM W posW hW p) K) (by positivity))
      (by positivity))
    rw [Nat.cast_mul,mul_pow (2:ℝ),div_mul_eq_div_div]
    apply le_of_eq
    ring
  · have h1 : roughConst K^2 * (Real.log p / Real.log N)^2 ≤ (N:ℝ)^(0.01:ℝ) :=
      (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hL hL')).trans hC
    exact (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (N:ℝ)^(0.96:ℝ))).trans
      (by rw [← Real.rpow_add hpN]; norm_num)

#print axioms rough_loss_of_quad
end
end Gaps.Sieve

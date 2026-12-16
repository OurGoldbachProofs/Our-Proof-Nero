import Q484.MovingCompare.CostShift

namespace Q484.MovingCompare
open Q484.Upper
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

private theorem round_error_bound {u k a ρ : ℕ} (hρ : (ρ : ℝ) ≤ (2 : ℝ)^u) :
    let ε := (1 : ℝ)/2^a
    ε + ρ * (ε * 2^k + (2^k + ε) * ε) ≤ ε * 2^(u+k+2) := by
  intro ε
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hu : (1 : ℝ) ≤ 2^u := one_le_pow₀ (by norm_num)
  have hk : (1 : ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have he : ε ≤ (2 : ℝ)^k :=
    (div_le_self (by norm_num : (0 : ℝ) ≤ 1) (one_le_pow₀ (by norm_num))).trans hk
  have h₁ := mul_le_mul_of_nonneg_left (hu.trans (le_mul_of_one_le_right (by positivity) hk)) hε
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hε)
    (show 0 ≤ (2 : ℝ)^u by positivity)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hρ
    (show 0 ≤ ε * 2^k + (2^k + ε) * ε by positivity))).trans ?_
  rw [pow_add (2 : ℝ) (u+k) 2, pow_add (2 : ℝ) u k]
  linarith only [h₁,h₂]

theorem round_budget {s d u a k : ℕ} {N prec : ℝ}
    (hs : s ≤ u) (hd : d ≤ 2^u) (hN : N ≤ (2 : ℝ)^u)
    (hp : 0 ≤ prec)
    (ha : prec + ((3*u + (u+1) + (u+k+1)*(s+1) + (2*u+k+2) : ℕ) : ℝ) ≤ a) :
    ∃ (bits : ℕ) (r M δ : ℝ),
      0 ≤ r ∧ 0 ≤ M ∧ 0 ≤ δ ∧
      N * r ≤ (2 : ℝ) ^ (-(bits : ℝ)) ∧
      r ≤ (2 : ℝ) ^ (-(bits : ℝ)) ∧
      N * (2^k+r) ≤ M ∧ 2^k+r ≤ M ∧
      ((s : ℝ) + 2) * M ^ (s + 1) * (2 : ℝ) ^ (-(bits : ℝ)) ≤ δ ∧
      Real.sqrt (Fintype.card (Entry s d)) * δ ≤ (2 : ℝ) ^ (-prec) ∧
      ∀ ρ : ℕ, (ρ : ℝ) ≤ (2 : ℝ)^u →
        let ε := (1 : ℝ)/2^a
        ε + ρ * (ε * 2^k + (2^k + ε) * ε) ≤ r := by
  let bits := a - (2*u+k+2)
  let r := (1 : ℝ)/2^a * 2^(u+k+2)
  let M := (2 : ℝ)^(u+k+1)
  have hr : 0 ≤ r := by unfold r; positivity
  have hm : 0 ≤ M := by unfold M; positivity
  have hu : (1 : ℝ) ≤ 2^u := one_le_pow₀ (by norm_num)
  have ha' : 3*u + (u+1) + (u+k+1)*(s+1) + (2*u+k+2) ≤ a := by
    exact_mod_cast ((le_add_of_nonneg_left hp).trans ha)
  have hb : bits + (2*u+k+2) = a := by unfold bits; omega
  have hw : (2 : ℝ)^u * r = (2 : ℝ)^(-(bits : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    unfold r
    conv_lhs => rw [← hb, pow_add (2 : ℝ) bits (2*u+k+2),
      show 2*u+k+2 = u + (u+k+2) by omega, pow_add (2 : ℝ) u (u+k+2)]
    field_simp
  have hunit := (le_mul_of_one_le_left hr hu).trans hw.le
  have hr1 : r ≤ 1 := hunit.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show -(bits : ℝ) ≤ 0 by simp))
  have hM : (2 : ℝ)^u * (2^k+r) ≤ M := by
    unfold M
    rw [pow_succ, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hr1,
      show (1 : ℝ) ≤ 2^k from one_le_pow₀ (by norm_num)]) (by positivity)
  refine ⟨bits,r,M,((s : ℝ) + 2) * M ^ (s + 1) * (2 : ℝ) ^ (-(bits : ℝ)),hr,hm,?_,(mul_le_mul_of_nonneg_right hN hr).trans hw.le,hunit,
    (mul_le_mul_of_nonneg_right hN (by positivity)).trans hM,
    (le_mul_of_one_le_left (by positivity) hu).trans hM,le_rfl,?_,
    fun ρ hρ => round_error_bound hρ⟩
  · positivity
  have he := shifted_count (n := s) (U := 3*u) hd (by omega)
  have hs' : (s : ℝ) + 2 ≤ (2 : ℝ)^(u+1) := by
    have h : u+1 < 2^(u+1) := Nat.lt_two_pow_self
    exact_mod_cast (show s+2 ≤ 2^(u+1) by omega)
  have hx : prec + ((3*u+(u+1)+(u+k+1)*(s+1) : ℕ) : ℝ) ≤ (bits : ℝ) := by
    have hbc := congrArg (fun n : ℕ => (n : ℝ)) hb
    rw [Nat.cast_add] at hbc
    rw [Nat.cast_add (3*u+(u+1)+(u+k+1)*(s+1))] at ha
    linarith only [hbc,ha]
  refine (mul_le_mul he (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs' (pow_nonneg hm (s+1))) (by positivity))
    (by positivity) (by positivity)).trans ?_
  unfold M
  rw [← mul_assoc, ← mul_assoc, ← pow_mul, ← pow_add, ← pow_add, ← Real.rpow_natCast,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hx])

end Q484.MovingCompare

import Q484.Tensor.LocalPath

namespace Q484.Criterion
open Q484.Tensor

theorem discWordBudget {X Y N : ℕ} {u size prec : ℝ}
    (hu : 0 ≤ u) (hs : 0 ≤ size) (hx : (X:ℝ) ≤ (2:ℝ)^u)
    (hy : (N:ℝ)*Y ≤ (2:ℝ)^prec)
    (hc : (u + size * ((Y:ℝ)+1)) * ((N:ℝ)+1) ≤ 9*prec) :
    let M := (2:ℝ)^size
    let B := max 1 (X:ℝ) * M^(Y+1)
    M^Y ≤ B ∧ (N:ℝ)*Y * B^(N+1) ≤ (2:ℝ)^(10*prec) := by
  intro M B
  have hm : 1 ≤ M := Real.one_le_rpow (by norm_num) hs
  have hm0 : 0 ≤ M := zero_le_one.trans hm
  have h2 : (0:ℝ) < 2 := by norm_num
  have hb : B ≤ (2:ℝ)^(u + size * ((Y:ℝ)+1)) := by
    unfold B M
    rw [Real.rpow_add h2, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_mul_natCast h2.le]
    exact mul_le_mul_of_nonneg_right (max_le (Real.one_le_rpow (by norm_num) hu) hx) (by positivity)
  constructor
  · exact (pow_le_pow_right₀ hm (Nat.le_succ Y)).trans
      (le_mul_of_one_le_left (pow_nonneg hm0 _) (le_max_left _ _))
  · have hb0 : 0 ≤ B := by unfold B; positivity
    calc
      _ ≤ (2:ℝ)^prec * ((2:ℝ)^(u + size*((Y:ℝ)+1)))^(N+1) :=
        mul_le_mul hy (pow_le_pow_left₀ hb0 hb _) (pow_nonneg hb0 _) (by positivity)
      _ ≤ (2:ℝ)^(10*prec) := by
        rw [← Real.rpow_mul_natCast h2.le, ← Real.rpow_add h2, Nat.cast_add, Nat.cast_one]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem discWordLoss {K : Type} [NormedField K] {a b : K}
    {M B prec : ℝ} {Y n N : ℕ} (hM : 1 ≤ M) (hB : M^Y ≤ B)
    (hn : n ≤ N) (hcost : (N:ℝ) * Y * B^(N+1) ≤ (2:ℝ)^(10*prec))
    (h : localPair (B^n) ((n:ℝ) * ((2:ℝ)^(-40*prec) * (Y:ℝ) * M^Y) * B^n) a b) :
    localPair (B^N) ((2:ℝ)^(-30*prec)) a b := by
  have hb : 1 ≤ B := (one_le_pow₀ hM).trans hB
  have hp : B^n ≤ B^N := pow_le_pow_right₀ hb hn
  have h0 : 0 ≤ B := zero_le_one.trans hb
  have hm : 0 ≤ M := zero_le_one.trans hM
  refine ⟨h.1.trans hp,h.2.1.trans hp,h.2.2.trans ?_⟩
  calc
    _ = (2:ℝ)^(-40*prec) * ((n:ℝ) * Y * (M^Y * B^n)) := by ring
    _ ≤ (2:ℝ)^(-40*prec) * ((N:ℝ) * Y * (B * B^N)) := by
      have hn' : (n:ℝ) ≤ N := by exact_mod_cast hn
      gcongr
    _ ≤ (2:ℝ)^(-40*prec) * (2:ℝ)^(10*prec) := by
      rw [← pow_succ']
      exact mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; congr 1; ring

end Q484.Criterion

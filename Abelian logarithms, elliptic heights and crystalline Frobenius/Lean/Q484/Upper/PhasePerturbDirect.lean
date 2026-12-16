import Q484.Upper.PhasePerturbBudget

namespace Q484.Upper

private theorem perturbDouble {x : ℝ} (hx : 4 ≤ x) : 2*x ≤ (2:ℝ)^x := by
  have h (n : ℕ) (hn : 4 ≤ n) : 2*(n+1) ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  have hf : 4 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; exact hx)
  have hcast : 2*((⌊x⌋₊:ℝ)+1) ≤ (2:ℝ)^⌊x⌋₊ := by exact_mod_cast h _ hf
  refine le_trans (by linarith [Nat.lt_floor_add_one x] : 2*x ≤ 2*((⌊x⌋₊:ℝ)+1)) (hcast.trans ?_)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by linarith))

theorem phasePerturbDirect {n s κ m J full : ℕ} {v a P H ε R z : ℝ} {sgn : ℤ}
    (hR : 12 ≤ R) (ht : 12 ≤ R^z) (hm : 4 ≤ m)
    (hj : (J:ℝ) ≤ m*R^z) (hf : (full:ℝ) ≤ R^z) (hsgn : sgn.natAbs ≤ 1)
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hp : 0 ≤ P) (hh : 0 ≤ H) (he : 0 ≤ ε)
    (hn : (n:ℝ) ≤ 2^((m:ℝ)*R^z)) (hv' : v ≤ 2^((m:ℝ)*R^z))
    (ha' : a ≤ 2^((m:ℝ)*R^z))
    (hs : (s:ℝ) ≤ 2^(R^z)) (hc : (κ:ℝ) ≤ 2^(R^z))
    (hp' : P ≤ 2^(R^z)) (hh' : H ≤ 2^(R^z)) :
    let K := J + full*(m-1)
    let L := max 1 (‖(sgn:ℂ)‖ * ((κ:ℝ) * (P * H)))
    let η := ‖(sgn:ℂ)‖ * ((κ:ℝ) * (P * ε))
    (n:ℝ)^2 * v * a * (1 * (K:ℝ) * (max 1 ((s:ℝ) * L))^K * η) ≤
      (2:ℝ)^((m:ℝ)*R^(2*z+2))*ε := by
  intro K L η
  have hr : ‖(sgn:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hsgn
  have hk : (K:ℝ) ≤ 2*m*R^z := by
    have h : K ≤ J+full*m := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at h'
    linarith [mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α := ℝ) m)]
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (K:ℝ) ≤ (2:ℝ)^((m:ℝ)*R^z) := by
    rw [mul_assoc] at hk
    exact hk.trans (perturbDouble (by nlinarith))
  exact phasePerturbBudget hR ht hv ha hp hh (norm_nonneg _) hr he hn hv' ha' hk' hs hc hp' hh' hk

end Q484.Upper
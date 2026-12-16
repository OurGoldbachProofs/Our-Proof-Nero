import Q484.Upper.PhasePerturbFinal

namespace Q484.Upper
open Q484.Scales Filter

theorem phasePerturbThresholdScale {m D : ℕ → ℕ} (h : PaperScale m D)
    {a₀ : ℝ} (ha : 0 < a₀) (z : ℝ) :
    ∀ᶠ i in atTop,
      (2:ℝ)^((m i:ℝ)*smoothR (m i)^(2*z+2)) *
        (2:ℝ)^(-4*precision a₀ (m i) (D i)) ≤ (2:ℝ)^(-3*precision a₀ (m i) (D i)) ∧
      2*(2:ℝ)^(-3*precision a₀ (m i) (D i)) ≤ (2:ℝ)^(-2*precision a₀ (m i) (D i)) := by
  have ha' : 0 < 2*a₀ := by positivity
  filter_upwards [h.absorb 0 1 0 (2*z+2) ha', h.threshold ha' 1,
    h.m_top.eventually (eventually_ge_atTop 1)] with i hr hd hm
  simp only [Real.rpow_zero, mul_one, one_mul] at hr
  have hm' : (1:ℝ) ≤ m i := by exact_mod_cast hm
  have hp : 1 ≤ precision a₀ (m i) (D i) := one_le_mul_of_one_le_of_one_le hm' hd
  have hb : (m i:ℝ)*smoothR (m i)^(2*z+2) ≤ precision a₀ (m i) (D i) :=
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
  constructor
  · rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hb])
  · conv_lhs => lhs; rw [← Real.rpow_one (2:ℝ)]
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hp])

variable {X Ω : Type} [Fintype X] [Fintype Ω] [DecidableEq X] [DecidableEq Ω]
    {V : Matrix X Ω ℂ} {A : Matrix Ω X ℂ}

theorem phasePerturbThreshold {s κ m J full D : ℕ} {v a P H ε R z a₀ : ℝ} {sgn : ℤ}
    (hAV : A * V = 1) (hVA : V * A = 1)
    (hR : 12 ≤ R) (ht : 12 ≤ R^z) (hm : 4 ≤ m)
    (hj : (J:ℝ) ≤ m*R^z) (hf : (full:ℝ) ≤ R^z) (hsgn : sgn.natAbs ≤ 1)
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hp : 0 ≤ P) (hh : 0 ≤ H) (he : 0 ≤ ε)
    (hn : (Fintype.card X:ℝ) ≤ 2^((m:ℝ)*R^z)) (hv' : v ≤ 2^((m:ℝ)*R^z))
    (ha' : a ≤ 2^((m:ℝ)*R^z))
    (hs : (s:ℝ) ≤ 2^(R^z)) (hc : (κ:ℝ) ≤ 2^(R^z))
    (hp' : P ≤ 2^(R^z)) (hh' : H ≤ 2^(R^z))
    (he' : ε ≤ (2:ℝ)^(-4*precision a₀ m D))
    (hscale : (2:ℝ)^((m:ℝ)*R^(2*z+2)) * (2:ℝ)^(-4*precision a₀ m D) ≤
      (2:ℝ)^(-3*precision a₀ m D)) :
    let K := J + full*(m-1)
    let L := max 1 (‖(sgn:ℂ)‖ * ((κ:ℝ) * (P * H)))
    let η := ‖(sgn:ℂ)‖ * ((κ:ℝ) * (P * ε))
    (Fintype.card Ω:ℝ)^2 * v * a * (1 * (K:ℝ) * (max 1 ((s:ℝ) * L))^K * η) ≤
      (2:ℝ)^(-3*precision a₀ m D) := by
  intro K L η
  rw [phaseCardEq hAV hVA]
  refine le_trans (phasePerturbDirect hR ht hm hj hf hsgn hv ha hp hh he hn hv' ha'
    hs hc hp' hh') ?_
  refine le_trans ?_ hscale
  exact mul_le_mul_of_nonneg_left he' (by positivity)

end Q484.Upper


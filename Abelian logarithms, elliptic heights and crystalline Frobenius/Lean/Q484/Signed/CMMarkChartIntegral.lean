import Q484.Signed.CMMarkFactorial
import Q484.Signed.SigmaAnalyticChart

namespace Q484.Signed
open PowerSeries

variable {K : Type} [NormedField K] {base : ℕ}

private theorem cm_chart_integral_product (t w : PowerSeries K) (n : ℕ)
    (ht : ∀ i ≤ n, (base : K)^i * (i.factorial : K) * coeff i t ∈ integralClosure ℤ K)
    (hw : ∀ i ≤ n, (base : K)^i * (i.factorial : K) * coeff i w ∈ integralClosure ℤ K) :
    (base : K)^n * (n.factorial : K) * coeff n (t*w) ∈ integralClosure ℤ K := by
  rw [coeff_mul, Finset.mul_sum]
  apply Subalgebra.sum_mem
  rintro ⟨i,j⟩ hij
  have h : i+j = n := by simpa using hij
  subst n
  have he : ((i+j).factorial : K) =
      ((i+j).choose j : K) * i.factorial * j.factorial := by
    simpa only [Nat.cast_mul] using congrArg (fun m : ℕ => (m : K))
      (Nat.add_choose_mul_factorial_mul_factorial i j).symm
  rw [he, pow_add]
  convert (integralClosure ℤ K).mul_mem
    ((integralClosure ℤ K).natCast_mem ((i+j).choose j))
    ((integralClosure ℤ K).mul_mem (ht i (by omega)) (hw j (by omega))) using 1
  ring

private theorem cm_chart_integral_step (f t w : PowerSeries K) (a b c d : K)
    (h : derivative f = C d + C a * (t*t) + C b * (t*w) + C c * (w*w))
    (n : ℕ)
    (ht : ∀ i ≤ n, (base : K)^i * (i.factorial : K) * coeff i t ∈ integralClosure ℤ K)
    (hw : ∀ i ≤ n, (base : K)^i * (i.factorial : K) * coeff i w ∈ integralClosure ℤ K)
    (ha : (base : K) * a ∈ integralClosure ℤ K)
    (hb : (base : K) * b ∈ integralClosure ℤ K)
    (hc : (base : K) * c ∈ integralClosure ℤ K)
    (hd : (base : K) * d ∈ integralClosure ℤ K) :
    (base : K)^(n+1) * ((n+1).factorial : K) * coeff (n+1) f ∈ integralClosure ℤ K := by
  have he : (base : K)^(n+1) * ((n+1).factorial : K) * coeff (n+1) f =
      (base : K)^(n+1) * (n.factorial : K) * coeff n (derivative f) := by
    rw [coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring
  have hd' : (base : K)^(n+1) * (n.factorial : K) * coeff n (C d) ∈ integralClosure ℤ K := by
    cases n
    · simpa using hd
    · simp [coeff_C]
  have aux (x y : K) (hx : (base : K) * x ∈ integralClosure ℤ K)
      (hy : (base : K)^n * (n.factorial : K) * y ∈ integralClosure ℤ K) :
      (base : K)^(n+1) * (n.factorial : K) * (x * y) ∈ integralClosure ℤ K := by
    rw [pow_succ]
    convert (integralClosure ℤ K).mul_mem hx hy using 1
    ring
  rw [he, h, map_add, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    mul_add, mul_add, mul_add]
  exact (integralClosure ℤ K).add_mem ((integralClosure ℤ K).add_mem
    ((integralClosure ℤ K).add_mem hd' (aux _ _ ha (cm_chart_integral_product t t n ht ht)))
    (aux _ _ hb (cm_chart_integral_product t w n ht hw)))
    (aux _ _ hc (cm_chart_integral_product w w n hw hw))

theorem cm_mark_chart_integral {E : WeierstrassCurve K} {v : PowerSeries K}
    (d : SigmaFormalChart E v)
    (h₂ : IsIntegral ℤ ((base : K) * E.a₂))
    (h₄ : IsIntegral ℤ ((base : K) * E.a₄))
    (h₆ : IsIntegral ℤ ((base : K) * E.a₆)) :
    CMFactorial base 1 d.t ∧ CMFactorial base 1 d.w := by
  have dw := sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent
  have hb := (integralClosure ℤ K).natCast_mem base
  have h2 : (2 : K) ∈ integralClosure ℤ K := by
    simpa using (integralClosure ℤ K).natCast_mem 2
  have h3 : (3 : K) ∈ integralClosure ℤ K := by
    simpa using (integralClosure ℤ K).natCast_mem 3
  have both (n : ℕ) :
      (base : K)^n * (n.factorial : K) * coeff n d.t ∈ integralClosure ℤ K ∧
      (base : K)^n * (n.factorial : K) * coeff n d.w ∈ integralClosure ℤ K := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp [coeff_zero_eq_constantCoeff, d.zero_t, d.zero_w]
      | succ n =>
        have ht (i : ℕ) (hi : i ≤ n) := (ih i (by omega)).1
        have hw (i : ℕ) (hi : i ≤ n) := (ih i (by omega)).2
        constructor
        · have eqt : derivative d.t = C 1 + C (-E.a₂) * (d.t*d.t) +
              C (-2*E.a₄) * (d.t*d.w) + C (-3*E.a₆) * (d.w*d.w) := by
            rw [d.tangent]
            simp only [map_one, map_mul, map_neg, map_ofNat]
            ring
          refine cm_chart_integral_step d.t d.t d.w (-E.a₂) (-2*E.a₄) (-3*E.a₆) 1 eqt n ht hw ?_ ?_ ?_ ?_
          · rw [mul_neg]
            exact (integralClosure ℤ K).neg_mem h₂
          · rw [mul_left_comm]
            exact (integralClosure ℤ K).mul_mem ((integralClosure ℤ K).neg_mem h2) h₄
          · rw [mul_left_comm]
            exact (integralClosure ℤ K).mul_mem ((integralClosure ℤ K).neg_mem h3) h₆
          · rwa [mul_one]
        · have eqw : derivative d.w = C 0 + C 3 * (d.t*d.t) +
              C (2*E.a₂) * (d.t*d.w) + C E.a₄ * (d.w*d.w) := by
            rw [dw]
            simp only [map_zero, map_mul, map_ofNat]
            ring
          refine cm_chart_integral_step d.w d.t d.w 3 (2*E.a₂) E.a₄ 0 eqw n ht hw ?_ ?_ ?_ ?_
          · exact (integralClosure ℤ K).mul_mem hb h3
          · rw [mul_left_comm]
            exact (integralClosure ℤ K).mul_mem h2 h₂
          · exact h₄
          · simp
  constructor
  · intro n
    rw [one_mul]
    exact (both n).1
  · intro n
    rw [one_mul]
    exact (both n).2

end Q484.Signed

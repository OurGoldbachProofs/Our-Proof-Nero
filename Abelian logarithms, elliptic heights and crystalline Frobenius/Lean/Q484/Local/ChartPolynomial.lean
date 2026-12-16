import Mathlib

namespace Q484.Local

variable {K ι : Type*} [Field K]

/-- Lines 905–908. At a finite place the coefficient budget bounds
each coefficient separately. At infinity it bounds their sum. -/
theorem chart_polynomial_bits (v : AbsoluteValue K ℝ)
    (P : MvPolynomial ι K) (z : ι → K) (d : ℕ) (c b : ℝ)
    (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hz : ∀ i, v (z i) ≤ (2 : ℝ) ^ b)
    (hd : ∀ a ∈ P.support, (∑ i ∈ a.support, a i) ≤ d)
    (coeff :
      ((∀ x y, v (x + y) ≤ max (v x) (v y)) ∧
        ∀ a ∈ P.support, v (P.coeff a) ≤ (2 : ℝ) ^ c) ∨
      (∑ a ∈ P.support, v (P.coeff a)) ≤ (2 : ℝ) ^ c) :
    0 ≤ c + b * d ∧ v (MvPolynomial.eval z P) ≤ (2 : ℝ) ^ (c + b * d) := by
  classical
  refine ⟨by positivity, ?_⟩
  rw [MvPolynomial.eval_eq, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  let f := fun a : ι →₀ ℕ => P.coeff a * ∏ i ∈ a.support, z i ^ a i
  have term (a) (ha : a ∈ P.support) :
      v (f a) ≤ v (P.coeff a) * ((2 : ℝ) ^ b) ^ d := by
    unfold f
    rw [map_mul, map_prod]
    apply mul_le_mul_of_nonneg_left _ (v.nonneg _)
    refine le_trans ?_ (pow_le_pow_right₀ (Real.one_le_rpow (by norm_num) hb) (hd a ha))
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => v.nonneg _) ?_
    intro i _
    rw [map_pow]
    exact pow_le_pow_left₀ (v.nonneg _) (hz i) _
  rcases coeff with ⟨ultra, h⟩ | h
  · suffices ∀ s : Finset (ι →₀ ℕ), s ⊆ P.support →
        v (∑ a ∈ s, f a) ≤ (2 : ℝ) ^ c * ((2 : ℝ) ^ b) ^ d from this _ le_rfl
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty, map_zero]
      positivity
    | @insert a s ha ih =>
      intro hs
      have hm := hs (Finset.mem_insert_self a s)
      rw [Finset.sum_insert ha]
      exact (ultra _ _).trans (max_le ((term a hm).trans
        (mul_le_mul_of_nonneg_right (h a hm) (by positivity)))
        (ih (fun _ hk => hs (Finset.mem_insert_of_mem hk))))
  · have triangle (s : Finset (ι →₀ ℕ)) : v (∑ a ∈ s, f a) ≤ ∑ a ∈ s, v (f a) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (v.add_le _ _).trans (add_le_add le_rfl ih)
    refine (triangle P.support).trans ((Finset.sum_le_sum term).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right h (by positivity)

/-- Weighted row heights for the correction and trace budgets. -/
theorem chart_polynomial_height {W : Type*} (places : Finset W)
    (w c b : W → ℝ) (d : ℕ) (C H : ℝ)
    (hc : ∑ v ∈ places, w v * c v ≤ C)
    (hb : ∑ v ∈ places, w v * b v ≤ H) :
    ∑ v ∈ places, w v * (c v + b v * d) ≤ C + H * d := by
  simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
  exact add_le_add hc (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))

end Q484.Local

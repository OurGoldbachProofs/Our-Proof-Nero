import Q484.Local.RegisterCost
import Q484.AddChange.LetterIdeal

namespace Q484.PositiveSection
open NumberField Q484.Local Q484.Smooth Q484.AddChange
open scoped NumberField

set_option maxHeartbeats 900000 in
theorem letterGoodFiniteOther {F : Type} [Field F] [NumberField F]
    (g : FinitePlace F → ℝ) (hg : ∀ v, 0 ≤ g v) (G : ℝ)
    (hc : ∀ q, coefficientCost q g (fun _ => 0) ≤ G)
    (aa : InfinitePlace F → ℝ) (bits d a b₀ J : ℕ) (hb : 0 < b₀) :
    ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ q, coefficientCost q f aa ≤
        (Real.log (((2 ^ bits * b₀ ^ J * J.factorial : ℕ) : ℝ)) +
          ((d + a * J : ℕ) : ℝ) * G) / Real.log 2 + coefficientCost ∅ (fun _ => 0) aa) ∧
      ∀ (v : FinitePlace F) (I : Ideal (𝓞 F)) (z : F),
        (∃ r ∈ I, 1 ≤ Real.exp (g v) * v (algebraMap (𝓞 F) F r)) →
        IdealClears (letterIdeal I bits d a b₀ J) z → v z ≤ (2 : ℝ)^f v := by
  let m := 2 ^ bits * b₀ ^ J * J.factorial
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hb _))
    (Nat.factorial_pos J)
  obtain ⟨b,hn,he,ht⟩ := registerFiniteCost (Ideal.span {(m : 𝓞 F)})
    (natCast_span_ne_bot hm) (fun _ => 0)
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let t := d + a * J
  refine ⟨fun v => (b v + (t : ℝ) * g v) / Real.log 2,
    fun v => div_nonneg (add_nonneg (hn v) (mul_nonneg (Nat.cast_nonneg _) (hg v))) hp.le,
    ?_, ?_⟩
  · intro q
    have h := add_le_add (ht q) (mul_le_mul_of_nonneg_left (hc q) (Nat.cast_nonneg (α := ℝ) t))
    simp only [coefficientCost, Finset.sum_empty, mul_zero, Finset.sum_const_zero,
      add_zero, normalizedLogNorm_natCast] at h
    unfold coefficientCost
    rw [Finset.sum_empty, zero_add]
    refine add_le_add ?_ le_rfl
    refine le_trans ?_ (div_le_div_of_nonneg_right h hp.le)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => by ring)
  · rintro v I z ⟨r,hr,hv⟩ hz
    have hmem : (↑((2 : ℕ)^bits) : 𝓞 F) * (r^d * (r^a * (b₀ : 𝓞 F))^J *
        (J.factorial : 𝓞 F)) ∈ letterIdeal I bits d a b₀ J :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
        (Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow hr d)
          (Ideal.pow_mem_pow (Ideal.mul_mem_mul (Ideal.pow_mem_pow hr a)
            (Ideal.subset_span (Set.mem_singleton _))) J))
          (Ideal.subset_span (Set.mem_singleton _)))
    obtain ⟨y,hy⟩ := hz _ hmem
    have hclear : IdealClears (Ideal.span {(m : 𝓞 F)})
        ((algebraMap (𝓞 F) F r)^t * z) := by
      apply idealClears_natCast
      have eq : (m : F) * ((algebraMap (𝓞 F) F r)^t * z) = algebraMap (𝓞 F) F y := by
        rw [← hy]
        simp only [m, t, map_mul, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow,
          pow_add, pow_mul, mul_pow]
        ring
      rw [eq]
      exact y.property
    have hs := he v _ (fun _ h => h) _ hclear
    rw [map_mul, map_pow] at hs
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ hp.ne',
      Real.exp_add, Real.exp_nat_mul, mul_comm (Real.exp (b v))]
    have hv' := one_le_pow₀ hv (n := t)
    rw [mul_pow] at hv'
    exact (le_mul_of_one_le_left (NonnegHomClass.apply_nonneg v z) hv').trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs (by positivity))

end Q484.PositiveSection

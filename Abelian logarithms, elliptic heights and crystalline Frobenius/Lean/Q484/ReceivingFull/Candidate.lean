import Q484.ReceivingFull.Alphabet
import Q484.Smooth.SimplexMass
import Q484.Tensor.Joint

namespace Q484.ReceivingFull
open Q484.Smooth Q484.Tensor Q484.Local MvPolynomial
open scoped Classical

theorem candidate_bounds {K F U V : Type} [Field K] [Field F] [Algebra K F] [Algebra K ℂ]
    [Fintype V] (q : U → MvPolynomial V F) (bits d J : ℕ) (radius δ P H budget : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d)
    (ha : ∀ (ψ : F →+* ℂ) u m, ‖ψ ((q u).coeff m)‖ ≤ Real.exp H)
    (hc : bits * Real.log 2 + d * Real.log (max 1 radius) + J * Real.log (1/δ) ≤
      2 * P * Real.log 2)
    (ht : 82 * P + 1 ≤ budget) (hb : (d:ℝ) ≤ budget)
    (hm : Fintype.card V * Real.log ((d:ℝ)+1) + H ≤ budget * Real.log 2) :
    (discCutoff bits d J radius δ (2*P) : ℝ) ≤ budget ∧
    (∀ u, ((q u).totalDegree:ℝ) ≤ budget) ∧
    ∀ (ψ : F →ₐ[K] ℂ) u, simplexMass (MvPolynomial.map ψ.toRingHom (q u)) ≤ (2:ℝ)^budget := by
  have hc' := cutoff82 bits d J radius δ P hc
  refine ⟨?_,fun u => (Nat.cast_le.mpr (hd u)).trans hb,?_⟩
  · by_cases h : 0 ≤ 82 * P
    · exact (Nat.cast_le.mpr hc').trans ((Nat.ceil_lt_add_one h).le.trans ht)
    · rw [Nat.ceil_eq_zero.mpr (lt_of_not_ge h).le] at hc'
      rw [Nat.eq_zero_of_le_zero hc', Nat.cast_zero]
      exact (Nat.cast_nonneg d).trans hb
  intro ψ u
  let f := MvPolynomial.map ψ.toRingHom (q u)
  have hs : f.support ⊆ (q u).support := by
    intro a ha'
    rw [mem_support_iff] at ha' ⊢
    intro he
    apply ha'
    unfold f
    rw [coeff_map, he, map_zero]
  calc
    simplexMass f ≤ ∑ _a ∈ f.support, Real.exp H := by
      apply Finset.sum_le_sum
      intro a _
      unfold f
      rw [coeff_map]
      exact ha ψ.toRingHom u a
    _ ≤ ((d:ℝ)+1)^Fintype.card V * Real.exp H := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos H).le
      exact_mod_cast (Finset.card_le_card hs).trans (joint_support_card (q u) (hd u))
    _ ≤ (2:ℝ)^budget := by
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_comm (Real.log 2)]
      apply (Real.log_le_log_iff (by positivity : 0 < ((d:ℝ)+1)^Fintype.card V * Real.exp H)
        (Real.exp_pos _)).mp
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp, Real.log_exp]
      exact hm

#print axioms candidate_bounds
end Q484.ReceivingFull


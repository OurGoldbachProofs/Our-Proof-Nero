import Q484.Smooth.SimplexMass
import Q484.Smooth.SimplexBasis

namespace Q484.Smooth
open MvPolynomial
variable {d J : ℕ}

theorem simplexBinom_mass (p : MvPolynomial (Fin d) ℂ) (n : ℕ) (hn : n ≤ J)
    (hp : simplexMass p ≤ (J : ℝ) + d + 1) :
    simplexMass (simplexBinom p n) ≤ ((J : ℝ) + d + 1 + J)^n := by
  unfold simplexBinom
  refine (simplexMass_mul _ _).trans ?_
  have h : simplexMass (C ((n.factorial : ℂ)⁻¹) : MvPolynomial (Fin d) ℂ) ≤ 1 := by
    refine (simplexMass_C _).trans ?_
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n.factorial from Nat.factorial_pos n))
  refine (mul_le_of_le_one_left (simplexMass_nonneg _) h).trans ((simplexMass_prod _ _).trans ?_)
  calc
    _ ≤ ∏ _k ∈ Finset.range n, ((J : ℝ) + d + 1 + J) := by
      refine Finset.prod_le_prod₀ (fun _ _ => simplexMass_nonneg _) fun k hk => ?_
      refine (simplexMass_sub _ _).trans (add_le_add hp ((simplexMass_C _).trans ?_))
      rw [Complex.norm_natCast]
      exact_mod_cast (Finset.mem_range.mp hk).le.trans hn
    _ = _ := by simp

theorem simplexBasis_mass (b : JetIndex d J) :
    simplexMass (simplexBasis b) ≤ ((J : ℝ) + d + 1 + J)^(J-1) := by
  have hb := b.property
  have h : simplexMass (C ((J-1 : ℕ) : ℂ) - ∑ i : Fin d, X i) ≤ (J : ℝ) + d + 1 := by
    refine (simplexMass_sub _ _).trans ?_
    have hc : simplexMass (C ((J-1 : ℕ) : ℂ) : MvPolynomial (Fin d) ℂ) ≤ J := by
      refine (simplexMass_C _).trans ?_
      rw [Complex.norm_natCast]
      exact_mod_cast Nat.sub_le J 1
    have hs : simplexMass (∑ i : Fin d, X i : MvPolynomial (Fin d) ℂ) ≤ d := by
      refine (simplexMass_sum _ _).trans ?_
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => simplexMass_X (ι := Fin d) i)
    exact (add_le_add hc hs).trans (le_add_of_nonneg_right zero_le_one)
  have hprod : simplexMass (∏ i, simplexBinom (X i) (b.val i)) ≤
      ((J : ℝ) + d + 1 + J)^(jetDegree b.val) := by
    refine (simplexMass_prod _ _).trans ?_
    rw [jetDegree, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => simplexMass_nonneg _) fun i _ => ?_
    apply simplexBinom_mass
    · exact (Finset.single_le_sum (f := b.val) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans hb.le
    · exact (simplexMass_X i).trans (le_add_of_nonneg_left (by positivity))
  unfold simplexBasis
  refine (simplexMass_mul _ _).trans ((mul_le_mul hprod
    (simplexBinom_mass _ _ (show J-1-jetDegree b.val ≤ J by omega) h)
    (simplexMass_nonneg _) (by positivity)).trans ?_)
  rw [← pow_add, Nat.add_sub_of_le (show jetDegree b.val ≤ J-1 by omega)]

end Q484.Smooth

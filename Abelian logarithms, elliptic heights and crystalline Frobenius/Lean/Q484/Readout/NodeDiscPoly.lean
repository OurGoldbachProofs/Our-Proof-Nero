import Q484.Local.DiscIndices
import Q484.Smooth.SimplexMass

namespace Q484.Readout
open Q484.Local Q484.Smooth MvPolynomial
noncomputable section

variable {F σ τ : Type} [Field F] {n : ℕ}
    (A : ℕ) (y : Fin n ⊕ τ → F) (P : (Fin n → ℕ) → MvPolynomial (Unit ⊕ σ) F)

def nodeDiscPoly : MvPolynomial (Unit ⊕ σ) F :=
  ∑ a ∈ discIndices n A, C (∏ i, y (.inl i) ^ a i) *
    X (.inl ()) ^ (∑ i, a i) * P a

theorem nodeDiscPoly_eval (ψ : F →+* ℂ) (z : Unit ⊕ σ → ℂ) :
    eval z (MvPolynomial.map ψ (nodeDiscPoly A y P)) =
      ∑ a ∈ discIndices n A, (∏ i, ψ (y (.inl i)) ^ a i) *
        z (.inl ()) ^ (∑ i, a i) * eval z (MvPolynomial.map ψ (P a)) := by
  simp only [nodeDiscPoly, map_sum, map_mul, map_C, map_prod, map_pow, map_X, eval_C, eval_X]

theorem nodeDiscPoly_degree {D : ℕ}
    (hP : ∀ a ∈ discIndices n A, (P a).totalDegree ≤ D) :
    (nodeDiscPoly A y P).totalDegree ≤ A + D := by
  unfold nodeDiscPoly
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hP a ha))
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, totalDegree_X_pow]
  exact (mem_discIndices _ _ _).mp ha

theorem nodeDiscPoly_mass (ψ : F →+* ℂ) {L B : ℝ} (hL : 1 ≤ L)
    (hy : ∀ i, ‖ψ (y (.inl i))‖ ≤ L)
    (hP : ∀ a ∈ discIndices n A, (∑ j ∈ (P a).support, ‖ψ ((P a).coeff j)‖) ≤ B) :
    (∑ j ∈ (nodeDiscPoly A y P).support, ‖ψ ((nodeDiscPoly A y P).coeff j)‖) ≤
      ((discIndices n A).card : ℝ) * (L ^ A * B) := by
  have hL0 := zero_lt_one.trans_le hL
  have hm (p : MvPolynomial (Unit ⊕ σ) F) :
      simplexMass (MvPolynomial.map ψ p) = ∑ j ∈ p.support, ‖ψ (p.coeff j)‖ := by
    simp only [simplexMass, support_map_of_injective p ψ.injective, coeff_map]
  rw [← hm, nodeDiscPoly, map_sum]
  refine (simplexMass_sum _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [map_mul, map_mul, map_C, map_pow, map_X]
  refine (simplexMass_mul _ _).trans (mul_le_mul ?_ ((hm (P a)).trans_le (hP a ha))
    (simplexMass_nonneg _) (by positivity))
  refine (simplexMass_mul _ _).trans ?_
  have hc : ‖ψ (∏ i, y (.inl i) ^ a i)‖ ≤ L ^ A := by
    rw [map_prod, norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (g := fun i => L ^ a i)
      (fun i _ => ?_)).trans ?_
    · rw [map_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _
    · rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ hL ((mem_discIndices _ _ _).mp ha)
  refine (mul_le_mul ((simplexMass_C _).trans hc) ((simplexMass_pow _ _).trans
    (pow_le_pow_left₀ (simplexMass_nonneg _) (simplexMass_X _) _))
    (simplexMass_nonneg _) (by positivity)).trans ?_
  simp

end
end Q484.Readout




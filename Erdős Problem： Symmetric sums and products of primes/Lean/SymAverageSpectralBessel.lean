import Mathlib
open Filter Topology
open scoped InnerProductSpace
namespace Sym.Average
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem weak_bessel (U : H ≃ₗᵢ[ℂ] H) (x : H) (A : H →L[ℂ] H) (f : Filter ℕ) [f.NeBot]
    (lim : ∀ z y : H, Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, ⟪z,(U^j) x⟫_ℂ * ⟪(U^j) x,y⟫_ℂ) / (n:ℂ)) f (𝓝 ⟪A z,y⟫_ℂ))
    (n : ℕ) (e : Fin n → H) (he : Orthonormal ℂ e) :
    ∑ i, ‖A (e i)‖ ^ 2 ≤ ‖x‖ ^ 4 := by
  let B := ∑ i, ‖A (e i)‖ ^ 2
  have hb : 0 ≤ B := by unfold B; positivity
  have aux (u : H) (hu : ‖u‖ = ‖x‖) :
      ‖∑ i, ⟪e i,u⟫_ℂ * ⟪u,A (e i)⟫_ℂ‖ ≤ (‖x‖ ^ 4 + B) / 2 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, (‖⟪e i,u⟫_ℂ‖ ^ 2 * ‖u‖ ^ 2 + ‖A (e i)‖ ^ 2) / 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul]
        apply (mul_le_mul_of_nonneg_left (norm_inner_le_norm u (A (e i))) (norm_nonneg ⟪e i,u⟫_ℂ)).trans
        nlinarith [sq_nonneg (‖⟪e i,u⟫_ℂ‖ * ‖u‖ - ‖A (e i)‖)]
      _ ≤ _ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul]
        have h : ∑ i, ‖⟪e i,u⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 := Orthonormal.sum_inner_products_le u he
        rw [← hu]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        gcongr
        exact (mul_le_mul_of_nonneg_right h (sq_nonneg ‖u‖)).trans (by apply le_of_eq; ring)
  have h := (tendsto_finsetSum Finset.univ (fun i _ => lim (e i) (A (e i)))).norm
  have eq : ‖∑ i, ⟪A (e i),A (e i)⟫_ℂ‖ = B := by
    refine Eq.trans ?_ (Complex.norm_of_nonneg hb)
    congr 1
    unfold B
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]
    <;> rfl
  rw [eq] at h
  have bound : B ≤ (‖x‖ ^ 4 + B) / 2 := by
    apply le_of_tendsto h
    apply Eventually.of_forall
    intro m
    simp only [← Finset.sum_div, norm_div, Complex.norm_natCast]
    by_cases hm : m = 0
    · simp [hm]; positivity
    rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)), Finset.sum_comm]
    refine (norm_sum_le _ _).trans ?_
    have step := Finset.sum_le_sum (s := Finset.range m)
      (fun j _ => aux ((U^j) x) ((U^j).norm_map x))
    simpa [mul_comm] using step
  change B ≤ _
  linarith
#print axioms weak_bessel
end Sym.Average

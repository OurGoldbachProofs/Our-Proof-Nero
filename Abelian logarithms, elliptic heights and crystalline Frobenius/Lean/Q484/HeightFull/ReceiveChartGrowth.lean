import Q484.HeightFull.ChartArgument
import Q484.HeightGrid.MassBounds

namespace Q484.HeightGrid
open Q484.Height Q484.Signed Q484.Crystal Q484.Criterion MvPolynomial
noncomputable section
variable {I J V F : Type} [Field F] [CharZero F]

theorem chartArgument_bound (row col : J → I) (n₀ : ℕ)
    (x : MarkParam I J → ℂ) {L : ℝ} (hx : ∀ i, ‖x i‖ ≤ L)
    (j : Option (MarkIndex I J)) (hl : 0 ≤ L) :
    ‖chartArgument row col n₀ x j‖ ≤ n₀ * (L + L * L + L * L) := by
  rcases j with _ | (i|e)
  · rw [chartArgument,norm_zero]; positivity
  · rw [chartArgument,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((hx _).trans
      (le_add_of_nonneg_right (mul_self_nonneg L) |>.trans
        (le_add_of_nonneg_right (mul_self_nonneg L)))) (by positivity)
  · rw [chartArgument,norm_mul,Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hp (i j : MarkParam I J) : ‖x i * x j‖ ≤ L * L := by
      rw [norm_mul]
      exact mul_le_mul (hx _) (hx _) (norm_nonneg _) hl
    exact (norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (hx _) (hp _ _))) (hp _ _))

theorem chartSubstitution_arch (row col : J → I) (n₀ : ℕ)
    (u : V → Option (MarkIndex I J)) (D : MvPolynomial V F)
    (σ : F →ₐ[ℚ] ℂ) {L : ℕ} (x : MarkParam I J → Fin L)
    {S : ℝ} (hd : (D.totalDegree : ℝ) ≤ S)
    (hc : ∀ a, ‖σ (D.coeff a)‖ ≤ Real.exp S) :
    ‖σ (eval (fun i => gridNode F (x i)) (chartSubstitution row col n₀ u D))‖ ≤
      D.support.card * (Real.exp S * ((1+n₀*(L+L*L+L*L) : ℕ) : ℝ)^⌈S⌉₊) := by
  classical
  let z := fun i => gridNode F (x i)
  let B := 1+n₀*(L+L*L+L*L)
  have hx (i) : ‖σ (z i)‖ ≤ (L : ℝ) := by
    simp only [z,gridNode,map_natCast,Complex.norm_natCast]
    exact_mod_cast (x i).isLt.le
  have hb (i) : ‖σ (chartArgument row col n₀ z (u i))‖ ≤ (B : ℝ) := by
    change ‖σ.toRingHom (chartArgument row col n₀ z (u i))‖ ≤ (B : ℝ)
    rw [chartArgument_map σ.toRingHom]
    refine (chartArgument_bound row col n₀ (σ.toRingHom ∘ z) hx _ (by positivity)).trans ?_
    unfold B
    push_cast
    exact le_add_of_nonneg_left zero_le_one
  have he : eval z (chartSubstitution row col n₀ u D) =
      eval (chartArgument row col n₀ z ∘ u) D := by
    simpa using chartSubstitution_eval (RingHom.id F) row col n₀ u D z
  change ‖σ (eval z _)‖ ≤ _
  rw [he]
  refine le_trans ?_ (nodeMass_le σ B (by unfold B; omega) D
    (d := ⌈S⌉₊) (by exact_mod_cast hd.trans (Nat.le_ceil S)) (fun a _ => hc a))
  rw [MvPolynomial.eval_eq,map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro d _
  rw [map_mul,norm_mul,map_prod,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  rw [map_pow,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb i) _

end
end Q484.HeightGrid

import Q484.Signed.CMVeloGroup
import Q484.Signed.RationalPencil

namespace Q484.Signed
open WeierstrassCurve.Affine Polynomial

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} (H : AddSubgroup W.Point) [Fintype H]

theorem velo_rational (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (c l : K) (hl : l ≠ 0)
    (h : Set.Infinite {x : ℚ | ∃ y : ℚ,
      (veloA H c).eval (x : K) / (veloB H l).eval (x : K) = (y : K)}) :
    ∃ a b : ℚ[X], a.Monic ∧ IsCoprime a b ∧ a.natDegree = Fintype.card H ∧
      b.natDegree < a.natDegree ∧ b ≠ 0 ∧ a.map (algebraMap ℚ K) = veloA H c ∧
      b.map (algebraMap ℚ K) = veloB H l ∧ ∀ x : ℚ, ((b.eval x : ℚ) : K) =
        l^2 * ∏ P ∈ (Finset.univ : Finset H).erase 0, ((x : K)-sigmaPointX (P : W.Point)) := by
  have hB : veloB H l ≠ 0 := by
    unfold veloB sigmaVeloB
    exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ hl))
      (Finset.prod_ne_zero_iff.mpr fun t _ => pow_ne_zero _ (monic_X_sub_C t.val).ne_zero)
  have hc := velo_coprime H h1 h3 c l hl
  obtain ⟨hm, hd, hlt⟩ := velo_degree H c l
  obtain ⟨a, b, ha, hb⟩ := rational_pencil_descent _ _ hB hc hm h
  rw [← ha] at hm hd
  rw [← ha, ← hb] at hc hlt
  rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective] at hd
  simp only [natDegree_map_eq_of_injective (algebraMap ℚ K).injective] at hlt
  refine ⟨a, b, ?_, rational_pencil_coprime a b hc, hd, hlt, ?_, ha, hb, ?_⟩
  · change a.leadingCoeff = 1
    apply (algebraMap ℚ K).injective
    rw [← leadingCoeff_map_of_injective (algebraMap ℚ K).injective, hm.leadingCoeff, map_one]
  · intro hzero
    exact hB (by rw [← hb, hzero, Polynomial.map_zero])
  · intro x
    have ev : (b.map (algebraMap ℚ K)).eval (algebraMap ℚ K x) =
        algebraMap ℚ K (b.eval x) := by rw [eval_map_apply]
    rw [hb] at ev
    have ev' : (veloB H l).eval (x : K) = ((b.eval x : ℚ) : K) := by simpa using ev
    rw [← ev', velo_group_prod H]
    change evalRingHom (x : K) (veloB H l) = _
    simp only [veloB, sigmaVeloB, map_mul, map_prod, map_pow, map_sub, coe_evalRingHom, eval_X, eval_C]

end Q484.Signed

import Q484.Spectral.GaussianMass

namespace Q484.Criterion
open Polynomial Finset Q484.Spectral

theorem pairedMass (P : ℂ[X]) (n : ℕ) :
    (∑ i ∈ Finset.range n, ‖(P + P.map (starRingEnd ℂ)).coeff i‖) ≤
      2 * ∑ i ∈ P.support, ‖P.coeff i‖ := by
  have h : (∑ i ∈ Finset.range n ∩ P.support, ‖P.coeff i‖) =
      ∑ i ∈ Finset.range n, ‖P.coeff i‖ := by
    refine sum_subset inter_subset_left ?_
    intro i hi hn
    have hz : P.coeff i = 0 := by
      by_contra hne
      exact hn (mem_inter.mpr ⟨hi, mem_support_iff.mpr hne⟩)
    simp [hz]
  calc
    _ ≤ 2 * ∑ i ∈ Finset.range n, ‖P.coeff i‖ := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [coeff_add, coeff_map, two_mul]
      exact (norm_add_le _ _).trans_eq (by simp)
    _ ≤ _ := by
      rw [← h]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => norm_nonneg _)
        (by norm_num)

theorem pairedGaussianMass (P : GaussianInt[X]) (n : ℕ) :
    let Q := P.map gaussianPlus
    (∑ i ∈ Finset.range n, ‖(Q + Q.map (starRingEnd ℂ)).coeff i‖) ≤
      2 * gaussianMass P := by
  intro Q
  refine (pairedMass Q n).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  simpa only [Q, coeff_map] using gaussianMass_partial P Q.support

theorem pairedChainMass {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℕ → Matrix ι ι GaussianInt[X]) (s t n : ℕ)
    (L : Matrix α ι GaussianInt[X]) (R : Matrix ι β GaussianInt[X])
    (B : ℝ) (hb : 0 ≤ B) (h : ∀ j < s, ∀ a b, gaussianMass (M j a b) ≤ B)
    (hl : ∀ i j, gaussianMass (L i j) ≤ B) (hr : ∀ i j, gaussianMass (R i j) ≤ B)
    (u : Fin t → α) (v : Fin t → β) :
    let Q := (∏ k, (L * polynomialChain M s * R) (u k) (v k)).map gaussianPlus
    (∑ i ∈ Finset.range n, ‖(Q + Q.map (starRingEnd ℂ)).coeff i‖) ≤
      2 * (((Fintype.card ι : ℝ) * B) ^ (s + 2)) ^ t := by
  intro Q
  refine (pairedGaussianMass (∏ k, (L * polynomialChain M s * R) (u k) (v k)) n).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have he := gaussianMass_matrix _ _ _ _
    (gaussianMass_matrix _ _ _ _ hl (gaussianMass_chain M s B h)) hr
  have hentry (k : Fin t) : gaussianMass ((L * polynomialChain M s * R) (u k) (v k)) ≤
      ((Fintype.card ι : ℝ) * B) ^ (s + 2) := by
    refine (he (u k) (v k)).trans (le_of_eq ?_)
    rw [pow_add]
    ring
  simpa using gaussianMass_prod univ _ _ (by positivity) hentry

end Q484.Criterion

import Q484.Criterion.DenseWeights
import Q484.Spectral.Trace
import Q484.Tensor.PoweredCartesian

namespace Q484.Tensor

-- At one selected finite place. The same global coefficients work for
-- every array entry. A bound on samples is used only to choose how
-- accurately to approximate coefficients in the completion.
theorem dense_sample_residual {F K J L : Type*} [Field F] [CharZero F]
    [NormedField K] (σ : F →+* K) (hσ : DenseRange σ)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (R : Subring F) (hr : ∀ a : F, ‖σ a‖ ≤ 1 → a ∈ R)
    (s : Finset L) (A : J → F) (T : L → J → F) (weights : L → K)
    (q : ℕ) (ξ : F) (M ε : ℝ) (hm : 0 < M) (he : 0 < ε)
    (hsize : ∀ a ∈ s, ∀ j, ‖σ (T a j)‖ ≤ M)
    (hscale : ‖σ ξ‖ * ε ≤ ‖σ ((2 : F) ^ q)‖)
    (herror : ∀ j, ‖σ (A j) - ∑ a ∈ s, weights a * σ (T a j)‖ ≤ ε) :
    ∃ c : L → F, ∀ j, Q484.Spectral.localMultiple (2 ^ q) (R : Set F)
      (ξ * (A j - ∑ a ∈ s, c a * T a j)) := by
  classical
  obtain ⟨c, hc⟩ := Q484.Criterion.exists_dense_weights σ hσ weights
    (fun _ => ε / M) (fun _ => div_pos he hm)
  refine ⟨c, fun j => ?_⟩
  have hs : ∀ u : Finset L, u ⊆ s →
      ‖∑ a ∈ u, (weights a - σ (c a)) * σ (T a j)‖ ≤ ε := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp [he.le]
    | @insert a u ha ih =>
      intro hu
      rw [Finset.sum_insert ha]
      refine (ultra _ _).trans (max_le ?_ (ih (Finset.subset_insert _ _ |>.trans hu)))
      rw [norm_mul, norm_sub_rev]
      exact (mul_le_mul (hc a).le (hsize a (hu (Finset.mem_insert_self _ _)) j)
        (norm_nonneg _) (div_pos he hm).le).trans_eq (div_mul_cancel₀ _ hm.ne')
  have herr := (ultra _ _).trans (max_le (herror j) (hs s (Finset.Subset.refl _)))
  simp only [sub_mul, Finset.sum_sub_distrib, sub_add_sub_cancel] at herr
  have ht : (2 : F) ^ q ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨(ξ * (A j - ∑ a ∈ s, c a * T a j)) / (2 ^ q), hr _ ?_,
    (mul_div_cancel₀ _ ht).symm⟩
  have hn : σ ((2 : F) ^ q) ≠ 0 := (map_ne_zero σ).mpr ht
  rw [map_div₀, norm_div, div_le_iff₀ (norm_pos_iff.mpr hn),
    one_mul, map_mul, norm_mul, map_sub, map_sum]
  simp only [map_mul]
  exact (mul_le_mul_of_nonneg_left herr (norm_nonneg _)).trans hscale

open MvPolynomial

theorem powered_grid_residual {F K I J V : Type*} [Field F] [CharZero F]
    [NormedField K] [CharZero K] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V]
    (σ : F →+* K) (hσ : DenseRange σ)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (R : Subring F) (hr : ∀ a : F, ‖σ a‖ ≤ 1 → a ∈ R)
    (t d : ℕ) (p : Matrix I J (MvPolynomial V K))
    (hp : ∀ i j, (p i j).totalDegree ≤ d)
    (x : V → K) (nodes : V → Fin (t * d + 1) → K)
    (hnodes : ∀ v, Function.Injective (nodes v))
    (M : Matrix I J K) {B δ : ℝ} (hB : 1 ≤ B) (hd : 0 < δ)
    (hf : ∀ i j, ‖M i j‖ ≤ B)
    (hg : ∀ i j, ‖eval x (p i j)‖ ≤ B)
    (he : ∀ i j, ‖M i j - eval x (p i j)‖ ≤ δ)
    (A : (Fin t → I) × (Fin t → J) → F)
    (T : (V → Fin (t * d + 1)) → (Fin t → I) × (Fin t → J) → F)
    (hA : ∀ ij, σ (A ij) = pathTensor M ij.1 ij.2)
    (hT : ∀ a ij, σ (T a ij) =
      pathTensor (p.map (eval (fun v => nodes v (a v)))) ij.1 ij.2)
    (q : ℕ) (ξ : F) (bound : ℝ) (hm : 0 < bound)
    (hsize : ∀ a ij, ‖σ (T a ij)‖ ≤ bound)
    (hscale : ‖σ ξ‖ * (δ * B ^ t) ≤ ‖σ ((2 : F) ^ q)‖) :
    ∃ c : (V → Fin (t * d + 1)) → F, ∀ ij,
      Q484.Spectral.localMultiple (2 ^ q) (R : Set F)
        (ξ * (A ij - ∑ a, c a * T a ij)) := by
  have hb : 0 < B := zero_lt_one.trans_le hB
  refine dense_sample_residual σ hσ ultra R hr Finset.univ A T
    (fun a => ∏ v, (Lagrange.basis Finset.univ (nodes v) (a v)).eval (x v))
    q ξ bound (δ * B ^ t) hm (by positivity) (fun a _ => hsize a) hscale ?_
  intro ij
  rw [hA]
  have hw := powered_cartesian_error ultra t d p hp x nodes hnodes M hB hd.le
    hf hg he ij.1 ij.2
  simp only [hT]
  exact le_trans (le_of_eq (by
    congr 2
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _)) hw

end Q484.Tensor


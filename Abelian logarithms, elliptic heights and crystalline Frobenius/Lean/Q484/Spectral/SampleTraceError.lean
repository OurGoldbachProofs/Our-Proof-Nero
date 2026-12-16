import Mathlib

namespace Q484.Spectral

open Finset

/- §13, second trace construction. Telescope at a fixed output word.
The bound uses one common upper bound for samples and approximants. -/
theorem sample_word_error {ι : Type*} (s : Finset ι) (u v : ι → ℂ)
    (M ε : ℝ) (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hu : ∀ j, ‖u j‖ ≤ M) (hv : ∀ j, ‖v j‖ ≤ M)
    (hd : ∀ j, ‖u j - v j‖ ≤ ε) :
    ‖(∏ j ∈ s, u j) - ∏ j ∈ s, v j‖ ≤ (s.card : ℝ) * ε * M ^ (s.card - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    by_cases hs : s.card = 0
    · rw [card_eq_zero.mp hs]
      simpa using hd i
    have hp : ‖∏ j ∈ s, v j‖ ≤ M ^ s.card := by
      rw [norm_prod]
      have hprod (t : Finset ι) : (∏ j ∈ t, ‖v j‖) ≤ M ^ t.card := by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert j t hj ht =>
          rw [prod_insert hj, card_insert_of_notMem hj, pow_succ']
          exact mul_le_mul (hv j) ht (prod_nonneg fun _ _ => norm_nonneg _) hM
      exact hprod s
    rw [show u i * (∏ j ∈ s, u j) - v i * (∏ j ∈ s, v j) =
      u i * ((∏ j ∈ s, u j) - ∏ j ∈ s, v j) +
      (u i - v i) * (∏ j ∈ s, v j) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul (hu i) ih (norm_nonneg _) hM)
      (mul_le_mul (hd i) hp (norm_nonneg _) he)).trans ?_
    have hpow : M * M ^ (s.card - 1) = M ^ s.card := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ s.card)]
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by linear_combination (s.card : ℝ) * ε * hpow)

/- Index σ ranges over embeddings and j over the combined (v,j) sample
list. The norm is Frobenius for E = EuclideanSpace ℂ ι. -/
theorem sample_trace_error {σ J E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset σ) (t : Finset J) (Y : E) (main : σ → E)
    (c : σ → J → ℂ) (T Z : σ → J → E) (δ L ε : ℝ)
    (hmain : ‖Y - ∑ a ∈ s, main a‖ ≤ δ)
    (hc : ∀ a ∈ s, ∀ j ∈ t, ‖c a j‖ ≤ L)
    (hd : ∀ a ∈ s, ∀ j ∈ t, ‖T a j - Z a j‖ ≤ ε) :
    ‖Y - (∑ a ∈ s, (main a - ∑ j ∈ t, c a j • T a j)) -
      ∑ a ∈ s, ∑ j ∈ t, c a j • Z a j‖ ≤
      δ + (s.card : ℝ) * (t.card * (L * ε)) := by
  rw [sum_sub_distrib]
  have heq : Y - ((∑ a ∈ s, main a) - (∑ a ∈ s, ∑ j ∈ t, c a j • T a j)) -
      (∑ a ∈ s, ∑ j ∈ t, c a j • Z a j) =
      (Y - ∑ a ∈ s, main a) + ∑ a ∈ s, ∑ j ∈ t, c a j • (T a j - Z a j) := by
    simp only [smul_sub, sum_sub_distrib]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add hmain ?_)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ s, ∑ _j ∈ t, L * ε := by
      refine sum_le_sum fun a ha => (norm_sum_le _ _).trans ?_
      refine sum_le_sum fun j hj => ?_
      rw [norm_smul]
      exact mul_le_mul (hc a ha j hj) (hd a ha j hj) (norm_nonneg _)
        ((norm_nonneg _).trans (hc a ha j hj))
    _ = _ := by simp

theorem sample_array_error {ι κ : Type*} [Fintype κ] (s : Finset ι)
    (u v : κ → ι → ℂ) (T Z : EuclideanSpace ℂ κ)
    (hT : ∀ k, T k = ∏ j ∈ s, u k j) (hZ : ∀ k, Z k = ∏ j ∈ s, v k j)
    (M ε : ℝ) (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hu : ∀ k j, ‖u k j‖ ≤ M) (hv : ∀ k j, ‖v k j‖ ≤ M)
    (hd : ∀ k j, ‖u k j - v k j‖ ≤ ε) :
    ‖T - Z‖ ≤ Real.sqrt (Fintype.card κ) * ((s.card : ℝ) * ε * M ^ (s.card - 1)) := by
  let B := (s.card : ℝ) * ε * M ^ (s.card - 1)
  have hb : 0 ≤ B := by unfold B; positivity
  have hk (k : κ) : ‖(T - Z) k‖ ≤ B := by
    rw [PiLp.sub_apply, hT, hZ]
    exact sample_word_error s _ _ M ε hM he (hu k) (hv k) (hd k)
  rw [EuclideanSpace.norm_eq]
  calc
    _ ≤ Real.sqrt (∑ _k : κ, B ^ 2) := Real.sqrt_le_sqrt
      (sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hk k) 2)
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq hb]

theorem sample_trace_array_error {σ J ι κ : Type*} [Fintype κ]
    (s : Finset σ) (t : Finset J) (w : Finset ι) (Y : EuclideanSpace ℂ κ)
    (main : σ → EuclideanSpace ℂ κ) (c : σ → J → ℂ)
    (T Z : σ → J → EuclideanSpace ℂ κ) (u v : σ → J → κ → ι → ℂ)
    (δ L M ε : ℝ) (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hmain : ‖Y - ∑ a ∈ s, main a‖ ≤ δ)
    (hc : ∀ a ∈ s, ∀ j ∈ t, ‖c a j‖ ≤ L)
    (hT : ∀ a j k, T a j k = ∏ l ∈ w, u a j k l)
    (hZ : ∀ a j k, Z a j k = ∏ l ∈ w, v a j k l)
    (hu : ∀ a j k l, ‖u a j k l‖ ≤ M)
    (hd : ∀ a j k l, ‖u a j k l - v a j k l‖ ≤ ε) :
    ‖Y - (∑ a ∈ s, (main a - ∑ j ∈ t, c a j • T a j)) -
      ∑ a ∈ s, ∑ j ∈ t, c a j • Z a j‖ ≤
      δ + (s.card : ℝ) * (t.card * (L * (Real.sqrt (Fintype.card κ) *
        ((w.card : ℝ) * ε * (M + ε) ^ (w.card - 1))))) := by
  refine sample_trace_error s t Y main c T Z δ L _ hmain hc ?_
  intro a _ j _
  refine sample_array_error w (u a j) (v a j) _ _ (hT a j) (hZ a j)
    (M + ε) ε (add_nonneg hM he) he (fun k l => (hu a j k l).trans
      (le_add_of_nonneg_right he)) ?_ (hd a j)
  intro k l
  have h := norm_sub_le (u a j k l) (u a j k l - v a j k l)
  rw [sub_sub_cancel] at h
  exact h.trans (add_le_add (hu a j k l) (hd a j k l))

end Q484.Spectral

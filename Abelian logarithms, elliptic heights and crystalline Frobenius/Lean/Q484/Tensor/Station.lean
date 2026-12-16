import Q484.Tensor.LocalPath

namespace Q484.Tensor
open MvPolynomial

variable {I J V K W : Type*} [NormedField K]

/-- The same correction and the same coefficients are used at all nodes. -/
theorem stationSum (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (s : Finset W) (w a : W → K) (p : W → MvPolynomial V K) (c : K) (x : V → K)
    {B D δ : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ k ∈ s, ‖w k‖ ≤ B) (hc : ‖c‖ ≤ B * D)
    (hp : ∀ k ∈ s, localPair D δ (a k) (eval x (p k))) :
    localPair (B * D) (B * δ) (c + ∑ k ∈ s, w k * a k)
      (eval x (C c + ∑ k ∈ s, C (w k) * p k)) := by
  classical
  simp only [map_add, map_sum, map_mul, eval_C]
  induction s using Finset.induction_on with
  | empty => simpa [localPair, hc] using (show 0 ≤ B * δ from mul_nonneg hB hd)
  | @insert k s hk ih =>
    have H := ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))
      (fun i hi => hp i (Finset.mem_insert_of_mem hi))
    have h := hp k (Finset.mem_insert_self _ _)
    have hwk := hw k (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hk, Finset.sum_insert hk, add_left_comm c,
      add_left_comm c (w k * eval x (p k))]
    refine ⟨(ultra _ _).trans (max_le ?_ H.1),
      (ultra _ _).trans (max_le ?_ H.2.1), ?_⟩
    · rw [norm_mul]
      exact mul_le_mul hwk h.1 (norm_nonneg _) hB
    · rw [norm_mul]
      exact mul_le_mul hwk h.2.1 (norm_nonneg _) hB
    · rw [add_sub_add_comm, ← mul_sub]
      refine (ultra _ _).trans (max_le ?_ H.2.2)
      rw [norm_mul]
      exact mul_le_mul hwk h.2.2 (norm_nonneg _) hB

variable [Fintype I] [DecidableEq I]

/-- A word has at most n square factors and a last rectangular factor.
The bound is independent of the number of words. -/
theorem stationLocalPair (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (s : Finset W) (w : W → K) (c : Matrix I J K)
    (L : W → List (Matrix I I (MvPolynomial V K))) (D : W → Matrix I J (MvPolynomial V K))
    (R : W → List (Matrix I I K)) (E : W → Matrix I J K) (x : V → K)
    {B δ : ℝ} {n : ℕ} (hB : 1 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ k ∈ s, ‖w k‖ ≤ B) (hc : ∀ i j, ‖c i j‖ ≤ B * B ^ (n+1))
    (hl : ∀ k ∈ s, (L k).length ≤ n)
    (h : ∀ k ∈ s, List.Forall₂ (fun (A : Matrix I I K) (P : Matrix I I (MvPolynomial V K)) =>
      ∀ i j, localPair B δ (A i j) (eval x (P i j))) (R k) (L k))
    (he : ∀ k ∈ s, ∀ i j, localPair B δ (E k i j) (eval x (D k i j)))
    (i : I) (j : J) :
    localPair (B * B ^ (n+1)) (B * (δ * B ^ n))
      ((Matrix.of fun u v => c u v + ∑ k ∈ s, w k * ((R k).prod * E k) u v) i j)
      (eval x ((Matrix.of fun u v => C (c u v) +
        ∑ k ∈ s, C (w k) * ((L k).prod * D k) u v) i j)) := by
  have hb := zero_le_one.trans hB
  refine stationSum ultra s w (fun k => ((R k).prod * E k) i j)
    (fun k => ((L k).prod * D k) i j) (c i j) x hb (mul_nonneg hd (pow_nonneg hb n))
    hw (hc i j) ?_
  intro k hk
  have H := localPathBounds ultra (L k) (D k) (R k) (E k) x hb hd (h k hk) (he k hk) i j
  have hpow := pow_le_pow_right₀ hB (Nat.succ_le_succ (hl k hk))
  exact ⟨H.1.trans hpow, H.2.1.trans hpow,
    H.2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (hl k hk)) hd)⟩

end Q484.Tensor

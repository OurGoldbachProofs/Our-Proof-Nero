import Q484.Tensor.Block

namespace Q484.Smooth
open Q484.Tensor Finset

theorem waveRank {ι I : Type*} [Fintype I] (s : Finset ι) (w : ι → ℂ)
    (T : Matrix I I ℂ) (D E : ι → Matrix I I ℂ) (a r : ℝ)
    (ha : ((T - ∑ k ∈ s, w k • D k).rank : ℝ) ≤ a)
    (hr : ∀ k ∈ s, ((D k - E k).rank : ℝ) ≤ r) :
    ((T - ∑ k ∈ s, w k • E k).rank : ℝ) ≤ a + s.card * r := by
  classical
  have hsum (A B : Matrix I I ℂ) :
      ((A + B).rank : ℝ) ≤ (A.rank : ℝ) + B.rank := by
    exact_mod_cast rankSumBound A B
  have hc : ((∑ k ∈ s, w k • (D k - E k)).rank : ℝ) ≤ s.card * r := by
    clear ha
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [sum_insert hk, card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, add_comm ((s.card : ℝ) * r)]
      refine (hsum _ _).trans (add_le_add ?_ (ih (fun j hj => hr j (mem_insert_of_mem hj))))
      have hw : (w k • (D k - E k)).rank ≤ (D k - E k).rank := by
        simpa only [smul_mul_assoc, one_mul] using
          Matrix.rank_mul_le_right (w k • (1 : Matrix I I ℂ)) (D k - E k)
      exact le_trans (Nat.cast_le.mpr hw) (hr k (mem_insert_self _ _))
  have he : T - ∑ k ∈ s, w k • E k =
      (T - ∑ k ∈ s, w k • D k) + ∑ k ∈ s, w k • (D k - E k) := by
    simp only [smul_sub, sum_sub_distrib]
    abel
  rw [he]
  exact (hsum _ _).trans (add_le_add ha hc)

end Q484.Smooth

import Mathlib

namespace Q484.Criterion

open MvPolynomial

/- Section 5, lines 1555–61. The conjugate factors are viewed over
a common field. Descent to integral coefficients and the height bound
are separate steps. -/
variable {ι σ K : Type*} [Field K]

theorem normProduct_ne_zero (s : Finset ι) (P : ι → MvPolynomial σ K)
    (h : ∀ i ∈ s, P i ≠ 0) : (∏ i ∈ s, P i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr h

theorem normProduct_totalDegree (s : Finset ι) (P : ι → MvPolynomial σ K)
    (r : ℕ) (h : ∀ i ∈ s, (P i).totalDegree ≤ r) :
    (∏ i ∈ s, P i).totalDegree ≤ s.card * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul,
      Nat.add_comm (s.card * r) r]
    have hs := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine le_trans ?_ (Nat.add_le_add (h i (Finset.mem_insert_self _ _)) hs)
    apply MvPolynomial.totalDegree_mul

theorem normProduct_eval_le {L : Type*} [NormedField L]
    (s : Finset ι) (P : ι → MvPolynomial σ K) (f : K →+* L)
    (x : σ → L) (j : ι) (hj : j ∈ s)
    (h : ∀ i ∈ s, i ≠ j → ‖eval₂Hom f x (P i)‖ ≤ 1) :
    ‖eval₂Hom f x (∏ i ∈ s, P i)‖ ≤ ‖eval₂Hom f x (P j)‖ := by
  classical
  rw [map_prod, ← Finset.mul_prod_erase s (fun i => eval₂Hom f x (P i)) hj,
    norm_mul, norm_prod]
  apply mul_le_of_le_one_right (norm_nonneg _)
  have bound (t : Finset ι) (ht : t ⊆ s.erase j) :
      (∏ i ∈ t, ‖eval₂Hom f x (P i)‖) ≤ 1 := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      have hm := Finset.mem_erase.mp (ht (Finset.mem_insert_self i t))
      rw [Finset.prod_insert hi]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (ih fun _ hk => ht (Finset.mem_insert_of_mem hk))).trans (h i hm.2 hm.1)
  exact bound _ (fun _ hk => hk)

end Q484.Criterion

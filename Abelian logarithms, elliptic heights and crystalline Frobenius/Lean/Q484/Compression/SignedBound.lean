import Q484.Compression.PhaseSigned

namespace Q484.Compression

variable {k N : ℕ} {W A J : Type*}

private theorem signed_prod_bound {ι : Type*} (t : Finset ι)
    (f : ι → ℤ) (U : ι → ℕ) (h : ∀ j, (f j).natAbs ≤ U j) :
    (∏ j ∈ t, f j).natAbs ≤ ∏ j ∈ t, U j := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Int.natAbs_mul]
    exact Nat.mul_le_mul (h j) ih

variable (G B : W → A → Fin k → ℤ) (s : Finset (Fin k))
    (i : Fin k → Fin N) (w : W)

theorem signedFrequency_bound (a : A) (U : Fin k → ℕ)
    (hU : ∀ j, (N - 1) * (G w a j).natAbs + (B w a j).natAbs ≤ U j) :
    (signedFrequency G B s i w a).natAbs ≤ ∏ j, U j := by
  unfold signedFrequency
  rw [Int.natAbs_mul, Int.natAbs_pow]
  simp only [Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
  apply signed_prod_bound
  intro j
  refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add_right ?_ _).trans (hU j))
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (i j).isLt)

variable (Δ : A → J → ℤ) (j : J) (U : Fin k → ℕ) (D : ℕ)

theorem signedFrequency_finset_bound (t : Finset A)
    (hU : ∀ a ∈ t, ∀ r, (N - 1) * (G w a r).natAbs + (B w a r).natAbs ≤ U r)
    (hD : ∀ a ∈ t, (Δ a j).natAbs ≤ D) :
    (∑ a ∈ t, signedFrequency G B s i w a * Δ a j).natAbs ≤
      t.card * ((∏ r, U r) * D) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm (t.card * _)]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (signedFrequency_bound G B s i w a U (hU a (by simp))) (hD a (by simp))
    · exact ih (fun b hb => hU b (Finset.mem_insert_of_mem hb))
        (fun b hb => hD b (Finset.mem_insert_of_mem hb))

variable [Fintype A]

theorem signedFrequency_sum_bound
    (hU : ∀ a r, (N - 1) * (G w a r).natAbs + (B w a r).natAbs ≤ U r)
    (hD : ∀ a, (Δ a j).natAbs ≤ D) :
    (∑ a, signedFrequency G B s i w a * Δ a j).natAbs ≤
      Fintype.card A * ((∏ r, U r) * D) :=
  signedFrequency_finset_bound G B s i w Δ j U D Finset.univ
    (fun a _ => hU a) (fun a _ => hD a)

theorem signedFrequency_support_bound (t : Finset A)
    (hoff : ∀ a ∉ t, Δ a j = 0)
    (hU : ∀ a ∈ t, ∀ r, (N - 1) * (G w a r).natAbs + (B w a r).natAbs ≤ U r)
    (hD : ∀ a ∈ t, (Δ a j).natAbs ≤ D) :
    (∑ a, signedFrequency G B s i w a * Δ a j).natAbs ≤
      t.card * ((∏ r, U r) * D) := by
  rw [← Finset.sum_subset (Finset.subset_univ t)
    (f := fun a => signedFrequency G B s i w a * Δ a j)
    (fun a _ ha => by rw [hoff a ha, mul_zero])]
  exact signedFrequency_finset_bound G B s i w Δ j U D t hU hD

end Q484.Compression

import Mathlib

namespace Q473Plus.Lie.Greenberg

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem power_basis {M B : ℝ} (hM : 0 ≤ M) (hB : 1 ≤ B)
    (u : K) (hu : ‖u‖ ≤ B) (n : ℕ) (a : ℕ → K)
    (ha : ∀ i ≤ n, ‖a i‖ ≤ M) :
    ‖∑ i ∈ Finset.range (n+1), a i * u^i‖ ≤ M * B^n := by
  have aux (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ n) :
      ‖∑ i ∈ s, a i * u^i‖ ≤ M * B^n := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, norm_zero]; positivity
    | @insert i s hi ih =>
      have hn := hs i (Finset.mem_insert_self _ _)
      rw [Finset.sum_insert hi]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      refine max_le ?_ (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
      rw [norm_mul, norm_pow]
      exact mul_le_mul (ha i hn) ((pow_le_pow_left₀ (norm_nonneg _) hu i).trans
        (pow_le_pow_right₀ hB hn)) (by positivity) hM
  exact aux _ (fun _ hi => Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem monic_bound {M : ℝ} (hM : 1 ≤ M) (u : K) (n : ℕ) (a : ℕ → K)
    (ha : ∀ i ≤ n, ‖a i‖ ≤ M)
    (root : u^(n+1) + ∑ i ∈ Finset.range (n+1), a i * u^i = 0) :
    ‖u‖ ≤ M := by
  by_contra! hu
  have hpos : 0 < ‖u‖ := by linarith
  have h := power_basis (by linarith : 0 ≤ M) (hM.trans hu.le) u le_rfl n a ha
  have he := congrArg norm (eq_neg_of_add_eq_zero_left root)
  rw [norm_pow, norm_neg, pow_succ'] at he
  exact (not_lt.mpr (he.le.trans h)) (mul_lt_mul_of_pos_right hu (pow_pos hpos _))

/-- Bound all coordinates, including the chosen inverse, by the same
coefficient bound raised to the number of entries of a power basis. -/
theorem specialize_bound {M : ℝ} (hM : 1 ≤ M) (u : K) (n : ℕ) (a b : ℕ → K)
    (ha : ∀ i ≤ n, ‖a i‖ ≤ M) (hb : ∀ i ≤ n, ‖b i‖ ≤ M)
    (root : u^(n+1) + ∑ i ∈ Finset.range (n+1), a i * u^i = 0) :
    ‖∑ i ∈ Finset.range (n+1), b i * u^i‖ ≤ M^(n+1) := by
  rw [pow_succ']
  exact power_basis (by linarith) hM u (monic_bound hM u n a ha root) n b hb

theorem coefficient_bound {U : ℝ} (hU : 1 ≤ U) {q a : K} (hq : 1 ≤ ‖q‖ * U)
    {d D : ℕ} (hd : d ≤ D) (ha : ‖a * q^d‖ ≤ 1) :
    ‖a‖ ≤ U^D := by
  have h := one_le_pow₀ (n := d) hq
  rw [mul_pow] at h
  rw [norm_mul, norm_pow] at ha
  calc
    ‖a‖ ≤ ‖a‖ * (‖q‖^d * U^d) := le_mul_of_one_le_right (norm_nonneg _) h
    _ = ‖a‖ * ‖q‖^d * U^d := (mul_assoc _ _ _).symm
    _ ≤ 1 * U^d := mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ U^D := by rw [one_mul]; exact pow_le_pow_right₀ hU hd

theorem coordinate_bound {B : ℝ} (hB : 1 ≤ B) (A c t D n : ℕ)
    (u q : K) (a b : ℕ → K)
    (hq : 1 ≤ ‖q‖ * B^(A*(20*(c*(t+1)))))
    (ha : ∀ i ≤ n, ∃ d ≤ D, ‖a i * q^d‖ ≤ 1)
    (hb : ∀ i ≤ n, ∃ d ≤ D, ‖b i * q^d‖ ≤ 1)
    (root : u^(n+1) + ∑ i ∈ Finset.range (n+1), a i * u^i = 0) :
    ‖∑ i ∈ Finset.range (n+1), b i * u^i‖ ≤ B^((20*A*c*D*(n+1))*(t+1)) := by
  have hU : 1 ≤ B^(A*(20*(c*(t+1)))) := one_le_pow₀ hB
  have h := specialize_bound (one_le_pow₀ (n := D) hU) u n a b
    (by
      intro i hi
      obtain ⟨d,hd,h⟩ := ha i hi
      exact coefficient_bound hU hq hd h)
    (by
      intro i hi
      obtain ⟨d,hd,h⟩ := hb i hi
      exact coefficient_bound hU hq hd h) root
  rw [← pow_mul, ← pow_mul] at h
  rw [show (20*A*c*D*(n+1))*(t+1) = A*(20*(c*(t+1)))*(D*(n+1)) by ring]
  exact h

end Q473Plus.Lie.Greenberg

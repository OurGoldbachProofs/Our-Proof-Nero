import Mathlib

namespace Q484.Division

noncomputable def rootDiscr (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.rpow |(NumberField.discr K : ℝ)| (1 / (Module.finrank ℚ K : ℝ))

theorem rootDiscr_nonneg (K : Type*) [Field K] [NumberField K] :
    0 ≤ rootDiscr K :=
  Real.rpow_nonneg (abs_nonneg _) _

noncomputable def divisionBoundConstant (K : Type*) [Field K] [NumberField K]
    (S : Finset ℕ) : ℝ :=
  (Module.finrank ℚ K : ℝ) + rootDiscr K * ↑(∏ q ∈ S, q)

theorem divisionBoundConstant_pos (K : Type*) [Field K] [NumberField K]
    (S : Finset ℕ) : 0 < divisionBoundConstant K S := by
  unfold divisionBoundConstant
  exact add_pos_of_pos_of_nonneg (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K))
    (mul_nonneg (rootDiscr_nonneg K) (Nat.cast_nonneg _))

theorem prime_union_bound (S : Finset ℕ) (N : ℕ) (hN : 0 < N) :
    (∏ q ∈ S ∪ N.primeFactors, q) ≤ (∏ q ∈ S, q) * N := by
  have hsub : N.primeFactors \ S ⊆ N.primeFactors := Finset.sdiff_subset
  have hdvd : (∏ q ∈ N.primeFactors \ S, q) ∣ N := by
    apply dvd_trans _ (Nat.prod_primeFactors_dvd N)
    rw [← Finset.prod_sdiff hsub (f := fun q : ℕ => q)]
    exact dvd_mul_left _ _
  have heq : S ∪ N.primeFactors = S ∪ (N.primeFactors \ S) := by
    ext q
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdis : Disjoint S (N.primeFactors \ S) :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
  rw [heq, Finset.prod_union hdis]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hN hdvd)

/-- Polynomial estimate in the division-field paragraph of §2 (line 217).
The relative degree and the different estimate enter separately. -/
theorem division_polynomial_bound (K L : Type*) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsScalarTower ℚ K L]
    (S : Finset ℕ) (N b : ℕ) (hN : 0 < N)
    (hd : Module.finrank K L ≤ N ^ b)
    (hr : rootDiscr L ≤ rootDiscr K * ↑(Module.finrank K L) *
      ↑(∏ q ∈ S ∪ N.primeFactors, q)) :
    (Module.finrank ℚ L : ℝ) + rootDiscr L ≤
      divisionBoundConstant K S * (N : ℝ) ^ (b + 1) := by
  letI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hd' : (Module.finrank K L : ℝ) ≤ (N : ℝ) ^ b := by exact_mod_cast hd
  have hp : ((∏ q ∈ S ∪ N.primeFactors, q : ℕ) : ℝ) ≤
      ((∏ q ∈ S, q : ℕ) : ℝ) * N := by exact_mod_cast prime_union_bound S N hN
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  unfold divisionBoundConstant
  rw [add_mul, pow_succ, ← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (hd'.trans (le_mul_of_one_le_right (by positivity) h1)) (Nat.cast_nonneg _)
  · refine hr.trans ?_
    calc
      _ ≤ rootDiscr K * (N : ℝ) ^ b * (((∏ q ∈ S, q : ℕ) : ℝ) * N) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd' (rootDiscr_nonneg K)) hp
          (Nat.cast_nonneg _) (mul_nonneg (rootDiscr_nonneg K) (by positivity))
      _ = _ := by ring

end Q484.Division

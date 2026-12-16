import Q484.Rank.AffineIdeal

namespace Q484.Rank
open Matrix MvPolynomial

variable {K R S : Type*} [Field K] [CharZero K] [Fintype R] [Fintype S]

omit [CharZero K] in
private theorem equation_row_sum (M : Matrix R R K) (v : R → K) :
    affineEquation 0 (v ᵥ* M) = ∑ i, C (v i) * affineEquation 0 (fun r => M i r) := by
  simp only [affineEquation, vecMul, dotProduct, map_sum, map_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem rational_equation (B : Matrix R S ℚ) (v : R → K)
    (hv : v ᵥ* B.map (algebraMap ℚ K) = 0) :
    affineEquation 0 v ∈ Ideal.span ((fun u : R → ℚ =>
      affineEquation (0 : R → K) (fun r => algebraMap ℚ K (u r))) '' {u | u ᵥ* B = 0}) := by
  classical
  obtain ⟨D, hD⟩ := matrixSplit B
  let P := (1 : Matrix R R ℚ) - B * D
  have hP : P * B = 0 := by
    rw [show P = 1 - B * D from rfl, Matrix.sub_mul, Matrix.one_mul, hD, sub_self]
  have hm : P.map (algebraMap ℚ K) = 1 - B.map (algebraMap ℚ K) * D.map (algebraMap ℚ K) := by
    ext i j
    simp only [P, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, map_sub, apply_ite,
      map_one, map_zero, RingHom.map_matrix_mul]
  have he : v ᵥ* P.map (algebraMap ℚ K) = v := by
    rw [hm, vecMul_sub, vecMul_one, ← vecMul_vecMul, hv, zero_vecMul, sub_zero]
  rw [← he, equation_row_sum]
  apply Ideal.sum_mem
  intro i _
  apply Ideal.mul_mem_left
  apply Ideal.subset_span
  refine ⟨fun r => P i r, ?_, rfl⟩
  change P.row i ᵥ* B = 0
  rw [← single_one_vecMul, vecMul_vecMul, hP, vecMul_zero]

private theorem integer_multiple (u : R → ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ z : R → ℤ, ∀ i, (z i : ℚ) = (n : ℚ) * u i := by
  classical
  let n := ∏ i, (u i).den
  refine ⟨n, Finset.prod_ne_zero_iff.mpr (fun i _ => (u i).den_ne_zero), ?_⟩
  have hd (i : R) : (u i).den ∣ n := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose m hm using hd
  refine ⟨fun i => (m i : ℤ) * (u i).num, fun i => ?_⟩
  rw [hm i, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_comm ((u i).den : ℚ),
    mul_assoc, Rat.den_mul_eq_num]

theorem integer_equation (B : Matrix R S ℚ) (v : R → K)
    (hv : v ᵥ* B.map (algebraMap ℚ K) = 0) :
    affineEquation 0 v ∈ Ideal.span ((fun u : R → ℤ =>
      affineEquation (0 : R → K) (fun r => (u r : K))) ''
        {u | (fun r => (u r : ℚ)) ᵥ* B = 0}) := by
  refine (Ideal.span_le.mpr ?_) (rational_equation B v hv)
  rintro _ ⟨u, hu, rfl⟩
  change u ᵥ* B = 0 at hu
  obtain ⟨n, hn, z, hz⟩ := integer_multiple u
  have hzn : (fun r => (z r : ℚ)) = (n : ℚ) • u := funext hz
  have hzero : (fun r => (z r : ℚ)) ᵥ* B = 0 := by
    rw [hzn, smul_vecMul, hu, smul_zero]
  have hnK : (n : K) ≠ 0 := by exact_mod_cast hn
  have he (i : R) : algebraMap ℚ K (u i) = (n : K)⁻¹ * (z i : K) := by
    have h := congrArg (algebraMap ℚ K) (hz i)
    rw [map_intCast, map_mul, map_natCast] at h
    rw [h, inv_mul_cancel_left₀ hnK]
  have eq : affineEquation (0 : R → K) (fun i => algebraMap ℚ K (u i)) =
      C ((n : K)⁻¹) * affineEquation 0 (fun i => (z i : K)) := by
    simp only [affineEquation, he, map_mul, Finset.mul_sum, mul_assoc]
  dsimp only
  rw [eq]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨z, hzero, rfl⟩)

end Q484.Rank

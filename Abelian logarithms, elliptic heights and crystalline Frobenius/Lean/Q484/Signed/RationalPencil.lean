import Mathlib

namespace Q484.Signed
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

private noncomputable def pencilProject (l : K →ₗ[ℚ] ℚ) (P : K[X]) : ℚ[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C (l (P.coeff i)) * X ^ i

private theorem pencilCoeff (l : K →ₗ[ℚ] ℚ) (P : K[X]) (n : ℕ) :
    ((pencilProject l P).map (algebraMap ℚ K)).coeff n = (l (P.coeff n) : K) := by
  rw [coeff_map, pencilProject, finsetSum_coeff]
  by_cases h : n ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_eq_single_of_mem n h]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
  · have hn : P.natDegree < n := by simp at h; omega
    rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt hn]
    · simp
    intro i hi
    have he : i ≠ n := by rintro rfl; contradiction
    simp [Ne.symm he]

private theorem pencilEval (l : K →ₗ[ℚ] ℚ) (P : K[X]) (x : ℚ) :
    ((pencilProject l P).map (algebraMap ℚ K)).eval (x : K) =
      (l (P.eval (x : K)) : K) := by
  rw [pencilProject, Polynomial.eval_eq_sum_range (p := P), Polynomial.map_sum, _root_.map_sum,
    Polynomial.eval_finsetSum, Rat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have e : P.coeff i * (x : K)^i = (x^i) • P.coeff i := by
    simp [Algebra.smul_def, mul_comm]
  rw [e, map_smul]
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul, Rat.cast_mul, Rat.cast_pow, mul_comm] <;> simp

theorem rational_pencil_descent (A B : K[X]) (hB : B ≠ 0) (hc : IsCoprime A B)
    (hm : A.Monic)
    (h : Set.Infinite {x : ℚ | ∃ y : ℚ, A.eval (x : K) / B.eval (x : K) = (y : K)}) :
    ∃ a b : ℚ[X], a.map (algebraMap ℚ K) = A ∧ b.map (algebraMap ℚ K) = B := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ K).injective)
  have hl₁ : l 1 = 1 := by simpa using LinearMap.congr_fun hl (1 : ℚ)
  let F := fun P : K[X] => (pencilProject l P).map (algebraMap ℚ K)
  have cross : B * F A = A * F B := by
    apply mul_left_cancel₀ hB
    apply Polynomial.eq_of_infinite_eval_eq
    apply (h.image (Rat.cast_injective (α := K)).injOn).mono
    rintro _ ⟨x, ⟨y, hy⟩, rfl⟩
    change (B * (B * F A)).eval (x : K) = (B * (A * F B)).eval (x : K)
    simp only [eval_mul, F, pencilEval]
    by_cases hb : B.eval (x : K) = 0
    · simp [hb]
    have he : A.eval (x : K) = y • B.eval (x : K) := by
      simpa [Algebra.smul_def] using (div_eq_iff hb).mp hy
    rw [he, map_smul, smul_eq_mul, Rat.cast_mul, Algebra.smul_def]
    rw [show algebraMap ℚ K y = (y : K) by simp]
    ring
  have hle : (F A).natDegree ≤ A.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [show (F A).coeff n = _ from pencilCoeff l A n, coeff_eq_zero_of_natDegree_lt hn]
    simp
  have htop : (F A).coeff A.natDegree = 1 := by
    rw [show (F A).coeff A.natDegree = _ from pencilCoeff l A _, hm.coeff_natDegree, hl₁]
    simp
  have deg : (F A).natDegree = A.natDegree := le_antisymm hle
    (le_of_not_gt fun ht => one_ne_zero (htop.symm.trans (coeff_eq_zero_of_natDegree_lt ht)))
  have hmon : (F A).Monic := by
    change (F A).coeff (F A).natDegree = 1
    rwa [deg]
  have ha : F A = A := eq_of_monic_of_dvd_of_natDegree_le hm hmon
    (hc.dvd_of_dvd_mul_left ⟨F B, cross⟩) hle
  rw [ha, mul_comm B] at cross
  exact ⟨pencilProject l A, pencilProject l B, ha, (mul_left_cancel₀ hm.ne_zero cross).symm⟩

theorem rational_pencil_coprime (a b : ℚ[X])
    (hc : IsCoprime (a.map (algebraMap ℚ K)) (b.map (algebraMap ℚ K))) :
    IsCoprime a b := by
  apply IsRelPrime.isCoprime
  intro d da db
  apply isUnit_iff_dvd_one.mpr
  rw [← map_dvd_map' (algebraMap ℚ K), Polynomial.map_one]
  exact (hc.isUnit_of_dvd' ((map_dvd_map' _).mpr da) ((map_dvd_map' _).mpr db)).dvd

end Q484.Signed

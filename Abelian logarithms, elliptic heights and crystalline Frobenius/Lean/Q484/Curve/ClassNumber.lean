import Q484.Curve.ResidueOrder
import Q484.Curve.SmallIdeals
import Q484.Curve.PowerTraces

namespace Q484.Curve

open NumberField NumberField.InfinitePlace Module Ideal
open scoped Real nonZeroDivisors

theorem descentMinkowskiBound (hd : |discr DescentField| ≤ 3017) :
    (4 / Real.pi) ^ nrComplexPlaces DescentField *
      ((Nat.factorial (finrank ℚ DescentField) : ℝ) /
      (finrank ℚ DescentField : ℝ) ^ finrank ℚ DescentField *
      Real.sqrt |(discr DescentField : ℝ)|) < 4 := by
  have sig := card_add_two_mul_card_eq_rank DescentField
  rw [descentFieldDegree] at sig ⊢
  have hc : nrComplexPlaces DescentField ≤ 2 := by omega
  have hpi : 4 / Real.pi ≤ (4 / 3 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
  have hs : Real.sqrt |(discr DescentField : ℝ)| ≤ 55 := by
    apply (Real.sqrt_le_iff).mpr
    have he : |(discr DescentField : ℝ)| ≤ 3017 := by exact_mod_cast hd
    constructor <;> linarith
  calc
    _ ≤ (4 / 3 : ℝ) ^ 2 * ((Nat.factorial 5 : ℝ) / (5 : ℝ)^5 * 55) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact (pow_le_pow_left₀ (by positivity) hpi _).trans
          (pow_le_pow_right₀ (by norm_num) hc)
      · norm_num only [Nat.cast_ofNat]
        linarith only [hs]
    _ < 4 := by norm_num [Nat.factorial]

theorem descentPIDOfSmall (hd : |discr DescentField| ≤ 3017)
    (small : ∀ I : Ideal DescentIntegers, I.absNorm < 4 → 0 < I.absNorm → I = ⊤) :
    IsPrincipalIdealRing DescentIntegers := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le
  intro I h
  have hlt : (I : Ideal DescentIntegers).absNorm < 4 :=
    by exact_mod_cast h.trans_lt (descentMinkowskiBound hd)
  rw [small _ hlt (Ideal.absNorm_pos_of_nonZeroDivisors I)]
  exact top_isPrincipal

private def moment : ℕ → ℤ
  | 0 => 5
  | 2 => 2
  | 4 => 2
  | 5 => 5
  | 6 => 2
  | 7 => 7
  | 8 => 2
  | _ => 0

private def quinticGram : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => moment (i.val + j.val)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem quinticGramDet : quinticGram.det = 3017 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four, Matrix.det_fin_three,
    Matrix.submatrix_apply, quinticGram, Matrix.of_apply]
  decide +kernel

theorem descentDiscrBound
    (h1 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 1) = 0)
    (h2 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 2) = 2)
    (h3 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 3) = 0)
    (h4 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 4) = 2) :
    |discr DescentField| ≤ 3017 := by
  have rank : finrank ℤ DescentIntegers = 5 :=
    (NumberField.RingOfIntegers.rank DescentField).trans descentFieldDegree
  have h0 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 0) = 5 := by
    rw [pow_zero, ← map_one (algebraMap ℤ DescentIntegers), Algebra.trace_algebraMap, rank]
    norm_num
  have recu (n : ℕ) : Algebra.trace ℤ DescentIntegers (integralTheta ^ (5+n)) =
      Algebra.trace ℤ DescentIntegers (integralTheta ^ (3+n)) +
      Algebra.trace ℤ DescentIntegers (integralTheta ^ n) := by
    rw [pow_add, integralThetaRelation, add_mul, one_mul, ← pow_add, map_add]
  have h5 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 5) = 5 := by
    rw [show 5 = 5+0 from rfl, recu, h0, show 3+0 = 3 from rfl, h3]; norm_num
  have h6 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 6) = 2 := by
    rw [show 6 = 5+1 from rfl, recu, h1, show 3+1 = 4 from rfl, h4]; norm_num
  have h7 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 7) = 7 := by
    rw [show 7 = 5+2 from rfl, recu, h2, show 3+2 = 5 from rfl, h5]; norm_num
  have h8 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 8) = 2 := by
    rw [show 8 = 5+3 from rfl, recu, h3, show 3+3 = 6 from rfl, h6]; norm_num
  have hm (n : ℕ) (hn : n ≤ 8) :
      Algebra.trace ℤ DescentIntegers (integralTheta ^ n) = moment n := by
    interval_cases n
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
  let v : Fin 5 → DescentIntegers := fun i => integralTheta ^ i.val
  have he : Algebra.traceMatrix ℤ v = quinticGram := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    change Algebra.trace ℤ DescentIntegers (integralTheta ^ i.val * integralTheta ^ j.val) =
      moment (i.val + j.val)
    rw [← pow_add]
    exact hm _ (by omega)
  have hv : Algebra.discr ℤ v = 3017 := by
    rw [Algebra.discr_def, he, quinticGramDet]
  let b := Module.finBasisOfFinrankEq ℤ DescentIntegers rank
  have hd : discr DescentField ∣ 3017 := by
    rw [← hv, ← b.toMatrix_map_vecMul v, Algebra.discr_of_matrix_vecMul,
      NumberField.discr_eq_discr DescentField b]
    exact dvd_mul_left _ _
  apply Int.le_of_dvd (by norm_num)
  rcases abs_choice (discr DescentField) with h | h
  · rw [h]; exact hd
  · rw [h, neg_dvd]; exact hd

theorem descentClassNumberOfTraces
    (h1 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 1) = 0)
    (h2 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 2) = 2)
    (h3 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 3) = 0)
    (h4 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 4) = 2) :
    NumberField.classNumber DescentField = 1 :=
  NumberField.classNumber_eq_one_iff.mpr
    (descentPIDOfSmall (descentDiscrBound h1 h2 h3 h4)
      (quintic_small_ideal integralTheta integralThetaRelation))

theorem descentClassNumber : NumberField.classNumber DescentField = 1 :=
  descentClassNumberOfTraces powerTraceOne powerTraceTwo powerTraceThree powerTraceFour

theorem descentPID : IsPrincipalIdealRing DescentIntegers :=
  NumberField.classNumber_eq_one_iff.mp descentClassNumber

#print axioms descentClassNumber
end Q484.Curve








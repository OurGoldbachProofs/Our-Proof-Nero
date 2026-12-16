import Q484.Crystal.PDPrimitiveTwo
import Q484.Crystal.PDExact

namespace Q484.Crystal
open Polynomial Finset
noncomputable section

variable {R : Type*} [CommRing R] {I : Ideal R}

def pdSubstituteAdd (f : ℕ →₀ R) (i j : ℕ) : R := f (i+j)

theorem pdSubstituteAdd_chain (f : ℕ →₀ R) :
    pdDiffLeft (pdSubstituteAdd f) = pdSubstituteAdd (pdDiff f) ∧
    pdDiffRight (pdSubstituteAdd f) = pdSubstituteAdd (pdDiff f) := by
  constructor <;> funext i j <;>
    simp [pdDiffLeft, pdDiffRight, pdSubstituteAdd, Nat.succ_add, Nat.add_assoc]

theorem pdIntegral_coeff_triangle (x : R) (P : R[X]) :
    (fun i j => if j = 0 then pdIntegral x P i else 0) +
      pdPrimitive_increment (pdExpansion x P) = pdSubstituteAdd (pdIntegral x P) := by
  apply pdPrimitive_three_add
  · rw [(pdSubstituteAdd_chain _).1, (pdIntegral_spec _ _).1]
    funext i j
    rw [Pi.add_apply, Pi.add_apply, pdPrimitive_increment_left]
    simp [pdDiffLeft, pdSubstituteAdd, pdIntegral]
  · rw [(pdSubstituteAdd_chain _).2, (pdIntegral_spec _ _).1]
    funext i j
    rw [Pi.add_apply, Pi.add_apply, pdPrimitive_increment_right]
    simp [pdDiffRight, pdSubstituteAdd]
  · simp [pdIntegral]
  · simp [pdPrimitive_increment]
  · simp [pdSubstituteAdd, pdIntegral]

variable (h : DividedPowers I) {a b : R}

def pdShift (a : R) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  Finsupp.linearCombination R fun n =>
    ∑ j ∈ range (n+1), Finsupp.single j (h.dpow (n-j) a)

theorem pdShift_single (a : R) (n : ℕ) (r : R) :
    pdShift h a (Finsupp.single n r) =
      r • ∑ j ∈ range (n+1), Finsupp.single j (h.dpow (n-j) a) := by
  simp [pdShift]

theorem pdEvaluate_shift (ha : a ∈ I) (hb : b ∈ I) (f : ℕ →₀ R) :
    pdEvaluate h b (pdShift h a f) = pdEvaluate h (a+b) f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single n r =>
    rw [pdShift_single, map_smul, map_sum, add_comm a b]
    simp only [pdEvaluate, Finsupp.linearCombination_single, smul_eq_mul, h.dpow_add' hb ha]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _

theorem pdShift_zero (a : R) (f : ℕ →₀ R) : pdShift h a f 0 = pdEvaluate h a f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf,hg]
  | single n r =>
    rw [pdShift_single]
    simp [Finsupp.single_apply, pdEvaluate]

theorem pdDiff_shift (a : R) (f : ℕ →₀ R) :
    pdDiff (pdShift h a f) = pdShift h a (pdDiff f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf,hg]
  | single n r =>
    cases n with
    | zero =>
      have hz : pdDiff (Finsupp.single 0 r) = 0 := by ext i; simp
      rw [hz, map_zero, pdShift_single]
      ext i
      simp
    | succ n =>
      have hs : pdDiff (Finsupp.single (n+1) r) = Finsupp.single n r := by
        rw [← pdPrimitive_single, pdDiff_primitive]
      rw [hs, pdShift_single, pdShift_single]
      ext i
      simp [Finsupp.single_apply]

theorem pdShift_expansion (ha : a ∈ I) (x : R) (P : R[X]) :
    pdShift h a (pdExpansion x P) = pdExpansion (x+a) P := by
  ext n
  induction n generalizing P with
  | zero =>
    rw [pdShift_zero, pdEvaluate_expansion h ha, pdExpansion_apply]
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one]
    change _ = (P.comp (X + C (x+a))).coeff 0
    rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]
  | succ n ih =>
    rw [← pdDiff_apply, pdDiff_shift, ← pdExpansion_derivative, ih, pdExpansion_derivative]
    rfl

theorem pdIntegral_triangle (ha : a ∈ I) (hb : b ∈ I) (x : R) (P : R[X]) :
    pdEvaluate h (a+b) (pdIntegral x P) =
      pdEvaluate h a (pdIntegral x P) + pdEvaluate h b (pdIntegral (x+a) P) := by
  have e := pdPrimitive_diff (pdShift h a (pdIntegral x P))
  rw [pdDiff_shift, (pdIntegral_spec _ _).1, pdShift_expansion h ha, pdShift_zero] at e
  change pdIntegral (x+a) P = _ at e
  rw [← pdEvaluate_shift h ha hb, e, map_sub]
  have ec (r : R) : pdEvaluate h b (Finsupp.single 0 r) = r := by
    simp [pdEvaluate, h.dpow_zero hb]
  rw [ec]
  abel

theorem pdIntegral_triangle_points {J : Type*} (z : J → R)
    (hz : ∀ i j, z j - z i ∈ I) (i j k : J) (P : R[X]) :
    pdEvaluate h (z k - z i) (pdIntegral (z i) P) =
      pdEvaluate h (z j - z i) (pdIntegral (z i) P) +
      pdEvaluate h (z k - z j) (pdIntegral (z j) P) := by
  have e := pdIntegral_triangle h (hz i j) (hz j k) (z i) P
  rw [show z j - z i + (z k - z j) = z k - z i by abel,
    show z i + (z j - z i) = z j by abel] at e
  exact e

end
end Q484.Crystal



import Q484.Local.CoefficientHeight
import Q484.Local.PlaceProduct
import Q484.Upper.PolyWordArch
import Q484.Upper.PolyWordFinite

namespace Q484.Upper
open Q484.Local NumberField MvPolynomial

variable {F V Y Ξ : Type} [Field F] [NumberField F] [Fintype V]
    [Fintype Y] [DecidableEq Y]

theorem polyJointCost (s : Finset (FinitePlace F)) (f : FinitePlace F → ℝ)
    (a : InfinitePlace F → ℝ) (n t : ℝ) :
    coefficientCost s (fun v => n * f v) (fun v => n * (t + a v)) =
      n * (coefficientCost s f a + t) := by
  have hfin : (∑ v ∈ s, n * f v / (Module.finrank ℚ F : ℝ)) =
      n * ∑ v ∈ s, f v / (Module.finrank ℚ F : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold coefficientCost
  rw [hfin]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, infinite_weight_normalized, one_mul]
  have ha : (∑ v : InfinitePlace F, (v.mult : ℝ) / Module.finrank ℚ F * (n * a v)) =
      n * ∑ v : InfinitePlace F, (v.mult : ℝ) / Module.finrank ℚ F * a v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [ha]
  ring

theorem polyJoint (A : Ξ → Matrix Y Y (MvPolynomial V F)) (n : ℕ)
    {D : ℕ} {H : ℝ} (hd : ∀ x i j, (A x i j).totalDegree ≤ D)
    (hA : jointEnvelope (fun z => ∃ x i j e, (A x i j).coeff e = z) H) :
    jointEnvelope (fun z => ∃ L : List Ξ, L.length ≤ n ∧
      ∃ i j e, ((L.map A).prod i j).coeff e = z)
      (n * (H + Real.log (max 1 (Fintype.card Y : ℝ) *
        ((D : ℝ)+1)^Fintype.card V))) := by
  obtain ⟨f,a,hf,ha,hfin,harch,hcost⟩ := hA
  let B := max 1 (Fintype.card Y : ℝ) * ((D : ℝ)+1)^Fintype.card V
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    (one_le_pow₀ (by simp))
  have ht := Real.log_nonneg hB
  refine ⟨fun v => n * f v, fun v => n * (Real.log B + a v),
    fun v => mul_nonneg (Nat.cast_nonneg _) (hf v),
    fun v => mul_nonneg (Nat.cast_nonneg _) (add_nonneg ht (ha v)), ?_, ?_, ?_⟩
  · rintro v _ ⟨L,hL,i,j,e,rfl⟩
    have hv : 1 ≤ Real.exp (f v) := by simpa using Real.exp_le_exp.mpr (hf v)
    refine (polyWordFinite v A L hv (fun x _ i j e =>
      hfin v _ ⟨x,i,j,e,rfl⟩) i j e).trans ?_
    rw [Real.exp_nat_mul]
    exact pow_le_pow_right₀ hv hL
  · rintro v _ ⟨L,hL,i,j,e,rfl⟩
    have hv : 1 ≤ Real.exp (a v) := by simpa using Real.exp_le_exp.mpr (ha v)
    refine (polyWordArch v A L hv (fun x _ => hd x)
      (fun x _ i j e => harch v _ ⟨x,i,j,e,rfl⟩) i j e).trans ?_
    rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (zero_lt_one.trans_le hB)]
    exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hB hv) hL
  · intro s
    rw [polyJointCost]
    exact mul_le_mul_of_nonneg_left (add_le_add (hcost s) le_rfl) (Nat.cast_nonneg _)

end Q484.Upper

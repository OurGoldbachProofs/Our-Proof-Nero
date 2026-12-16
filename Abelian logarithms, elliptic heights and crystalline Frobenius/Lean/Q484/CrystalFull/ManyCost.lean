import Q484.CrystalFull.ManyLeftStable
namespace Q484.CrystalFull
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]

def testMass (σ : Type) [DecidableEq σ] [Fintype σ] (h : ℕ)
    (tests : Finset (Fin 5 → ℤ)) : ℤ :=
  ∑ s : σ, ∑ z ∈ tests, ∑ i : Words σ h, ∑ l : Words σ h, |leftInteger s z i l|

/-- Only the two integer heights depend on the stage. The entire tensor
matrix cost is fixed once the degree and the finite tests have been chosen. -/
theorem small_of_heights {h : ℕ} (tests : Finset (Fin 5 → ℤ)) (m : ℕ)
    (a v : Words σ h → ℤ) (A V : ℤ) (ha : ∀ i, |a i| ≤ A) (hv : ∀ l, |v l| ≤ V)
    (hA : 0 ≤ A) (hV : 0 ≤ V)
    (cost : testMass σ h tests * (A * V) < 2 ^ m)
    (s : σ) (z : Fin 5 → ℤ) (hz : z ∈ tests) :
    |∑ i, a i * (∑ l, leftInteger s z i l * v l)| < (2 : ℤ) ^ m := by
  have hm : (∑ i : Words σ h, ∑ l : Words σ h, |leftInteger s z i l|) ≤
      testMass σ h tests := by
    unfold testMass
    calc
      _ ≤ ∑ b ∈ tests, ∑ i : Words σ h, ∑ l : Words σ h, |leftInteger s b i l| :=
        Finset.single_le_sum (fun b _ => by positivity) hz
      _ ≤ _ := Finset.single_le_sum (f := fun t => ∑ b ∈ tests, ∑ i : Words σ h, ∑ l : Words σ h,
        |leftInteger t b i l|) (fun t _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)
  refine lt_of_le_of_lt ?_ cost
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (mul_nonneg hA hV))
  simp only [Finset.sum_mul,Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro i _
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro l _
  rw [abs_mul,abs_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (ha i) (hv l) (abs_nonneg _) hA) (abs_nonneg _)

end
end Q484.CrystalFull


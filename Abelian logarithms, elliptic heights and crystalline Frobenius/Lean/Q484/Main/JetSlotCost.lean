import Q484.Upper.BoxPhysicalCosts

namespace Q484.Main
open Q484.Smooth Q484.Criterion Q484.Tensor Q484.Compression
set_option exponentiation.threshold 1100

/-- Change the total number of active slots before expanding the jet indices. -/
theorem jet_slot_cost {n m H N s U k F dim D : ℕ} (y R : ℝ) (same : m = n) :
    let T := fun t => Real.log (Fintype.card (sliceData H t N s)) + Real.log H + 1 +
      7*Real.log 2 + 600*Real.log U
    let width := fun t => ⌈Real.exp (T t)⌉₊
    let V := U*((waveIndices y).card+1)
    let copies := fun t => uniformActive (N^t) (width t) V
    (0 < width n ∧ k*(3*2^k) ≤ U ∧ (width n:ℝ) ≤ 2*Real.exp (T n) ∧
      Real.exp (T n) ≤ (D:ℝ)^(((1/2:ℝ)/4)*F) ∧ width n*V^1000 ≤ N^n ∧
      dim = N^n*H ∧ copies n*width n*H ≤ 2^U ∧
      (((waveIndices y).card*(k*(3*2^k))*(8*U^500) : ℕ):ℝ) ≤ R^3) →
    (0 < width m ∧ k*(3*2^k) ≤ U ∧ (width m:ℝ) ≤ 2*Real.exp (T m) ∧
      Real.exp (T m) ≤ (D:ℝ)^(((1/2:ℝ)/4)*F) ∧ width m*V^1000 ≤ N^m ∧
      dim = N^m*H ∧ copies m*width m*H ≤ 2^U ∧
      (((waveIndices y).card*(k*(3*2^k))*(8*U^500) : ℕ):ℝ) ≤ R^3) := by
  subst m
  exact fun h => h

end Q484.Main
#print axioms Q484.Main.jet_slot_cost

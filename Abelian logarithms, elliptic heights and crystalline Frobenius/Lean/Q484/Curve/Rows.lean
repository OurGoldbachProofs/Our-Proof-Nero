import Mathlib

namespace Q484.Curve

open scoped BigOperators

variable {K I J : Type*} [Field K] [DecidableEq I]

def isolatedRow (i : I) (x : J → K) : Matrix I J K :=
  Matrix.of fun r j => if r = i then x j else 0

/-- §12, lines 4419–4424. The wedge condition is the input from
intersection of general row spaces. Polarize against a vector with
one prescribed zero and one prescribed unit coordinate. -/
theorem rows_left_mul [Fintype I] [Nontrivial J]
    (F : Matrix I J K →ₗ[K] Matrix I J K)
    (wedge : ∀ (i r : I) (x : J → K) (k l : J),
      F (isolatedRow i x) r k * x l = F (isolatedRow i x) r l * x k) :
    ∃ A : Matrix I I K, ∀ X : Matrix I J K, F X = A * X := by
  classical
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  let A : Matrix I I K := Matrix.of fun r i => F (isolatedRow i (fun _ => 1)) r j
  have single : ∀ (i r : I) (x : J → K) (k : J),
      F (isolatedRow i x) r k = A r i * x k := by
    intro i r x k
    obtain ⟨l, hl⟩ := exists_ne k
    let y : J → K := fun a => if a = k then 0 else 1
    have polar (z : J → K) :
        F (isolatedRow i z) r k = F (isolatedRow i y) r l * z k := by
      have hadd : isolatedRow i (z + y) = isolatedRow i z + isolatedRow i y := by
        ext a b
        by_cases h : a = i <;> simp [isolatedRow, h]
      have hzero := wedge i r y k l
      have hyk : y k = 0 := if_pos rfl
      have hyl : y l = 1 := if_neg hl
      rw [hyk, hyl, mul_one, mul_zero] at hzero
      have h := wedge i r (z + y) k l
      rw [hadd, map_add, Matrix.add_apply, Matrix.add_apply, Pi.add_apply,
        Pi.add_apply, hyk, hyl, hzero, add_zero, add_zero, mul_add, mul_one,
        add_mul, wedge i r z k l] at h
      exact add_left_cancel h
    have hone := wedge i r (fun _ => 1) j k
    simp only [mul_one] at hone
    have hc := polar (fun _ => 1)
    simp only [mul_one] at hc
    exact (polar x).trans (congrArg (fun a => a * x k) (hone.trans hc).symm)
  refine ⟨A, fun X => ?_⟩
  have decomp : (∑ i : I, isolatedRow i (X i)) = X := by
    ext r k
    simp [Matrix.sum_apply, isolatedRow]
  ext r k
  calc
    F X r k = F (∑ i : I, isolatedRow i (X i)) r k := by rw [decomp]
    _ = (A * X) r k := by
      rw [map_sum, Matrix.sum_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ => single i r (X i) k

end Q484.Curve


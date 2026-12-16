import Q484.Compression.ProductMatrix
import Q484.Smooth.TensorShift

namespace Q484.Compression
open Finset Q484.Smooth

variable {m : ℕ} (N : ℕ) [NeZero N]

theorem piMatrix_cyclicShift (v : Fin m → ℤ) :
    piMatrix (X := fun _ : Fin m => Fin N) (Y := fun _ => Fin N)
      (fun j => cyclicShift N (v j)) = tensorCyclicShift N v := by
  ext x y
  simp only [piMatrix_apply, cyclicShift, tensorCyclicShift, Matrix.of_apply]
  by_cases h : (fun j => cyclicIndex (x j) (v j)) = y
  · rw [if_pos h]
    exact prod_eq_one fun j _ => if_pos (congrFun h j)
  · rw [if_neg h]
    obtain ⟨j,hj⟩ := not_forall.mp (mt funext h)
    exact prod_eq_zero (mem_univ j) (if_neg hj)

theorem fullShift (a : Fin m) (w : ℕ → ℂ) (u : ℕ → ℤ) (K : ℕ) :
    piMatrix (X := fun _ : Fin m => Fin N) (Y := fun _ => Fin N)
      (fun j => if j = a then ∑ k ∈ range K, w k • cyclicShift N (u k) else 1) =
      ∑ k ∈ range K, w k • tensorCyclicShift N (Pi.single a (u k)) := by
  have hz : cyclicShift N 0 = 1 := by
    ext i j
    have hi : cyclicIndex i 0 = i := by
      apply Fin.ext
      change (((i.val : ℤ) + 0) % (N : ℤ)).toNat = i.val
      rw [add_zero, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    simp [cyclicShift, hi, Matrix.one_apply]
  simp_rw [← piMatrix_cyclicShift]
  ext x y
  rw [piMatrix_apply, ← mul_prod_erase _ _ (mem_univ a), if_pos rfl,
    Matrix.sum_apply, Finset.sum_mul, Matrix.sum_apply]
  refine sum_congr rfl ?_
  intro k _
  rw [Matrix.smul_apply, Matrix.smul_apply, piMatrix_apply,
    ← mul_prod_erase _ _ (mem_univ a), Pi.single_eq_same, smul_eq_mul, smul_eq_mul,
    mul_assoc]
  congr 2
  refine prod_congr rfl ?_
  intro j hj
  have hja := (mem_erase.mp hj).1
  rw [if_neg hja, Pi.single_eq_of_ne hja, hz]

end Q484.Compression

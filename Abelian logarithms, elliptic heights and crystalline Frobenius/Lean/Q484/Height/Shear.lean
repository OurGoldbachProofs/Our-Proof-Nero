import Mathlib
import Q484.Height.Kernel

namespace Q484.Height

open scoped Matrix

variable {ι K L : Type*} [DecidableEq ι] [CommRing K] [CommRing L] [Algebra K L]

/-- The columns are the pivot and the vectors eᵢ - tᵢ e₀. -/
def heightShear (t : ι → K) : Matrix (Option ι) (Option ι) K :=
  Matrix.of fun a b => match a, b with
    | none, none => 1
    | none, some j => -t j
    | some _, none => 0
    | some i, some j => if i = j then 1 else 0

variable [Fintype ι]

theorem heightShear_left (t : ι → K) :
    heightShear (-t) * heightShear t = 1 := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_option, heightShear, Matrix.one_apply,
      mul_ite]

theorem heightShear_right (t : ι → K) :
    heightShear t * heightShear (-t) = 1 := by
  simpa using heightShear_left (-t)

private theorem heightShear_mul (t : ι → K) (M : Matrix (Option ι) (Option ι) L)
    (a : Option ι) (j : ι) :
    (M * (algebraMap K L).mapMatrix (heightShear t)) a (some j) =
      M a (some j) - M a none * algebraMap K L (t j) := by
  simp [Matrix.mul_apply, Fintype.sum_option, heightShear, apply_ite,
    sub_eq_add_neg, add_comm]

private theorem heightShear_transpose_mul (t : ι → K)
    (M : Matrix (Option ι) (Option ι) L) (i : ι) (b : Option ι) :
    (((algebraMap K L).mapMatrix (heightShear t))ᵀ * M) (some i) b =
      M (some i) b - algebraMap K L (t i) * M none b := by
  simp [Matrix.mul_apply, Fintype.sum_option, heightShear, apply_ite,
    ite_mul, sub_eq_add_neg, add_comm]

/-- Paper 2368–2373. The restricted form in logarithmic kernel coordinates. -/
theorem heightShear_apply (t : ι → K) (M : Matrix (Option ι) (Option ι) L)
    (i j : ι) :
    (((algebraMap K L).mapMatrix (heightShear t))ᵀ * M *
      (algebraMap K L).mapMatrix (heightShear t)) (some i) (some j) =
      M (some i) (some j) - algebraMap K L (t i) * M none (some j) -
      algebraMap K L (t j) * M (some i) none +
      algebraMap K L (t i) * algebraMap K L (t j) * M none none := by
  rw [heightShear_mul, heightShear_transpose_mul, heightShear_transpose_mul]
  ring

theorem heightShear_kernel {F : Type*} [Field F]
    (f : (Option ι → F) →ₗ[F] F) (h : f (Pi.single none 1) ≠ 0) (i : ι) :
    (fun j => heightShear (fun k => f (Pi.single (some k) 1) /
      f (Pi.single none 1)) j (some i)) = (logKernelBasis f h i).val := by
  rw [logKernelBasis_apply]
  funext j
  cases j <;> simp [heightShear, Pi.single_apply, eq_comm]

end Q484.Height

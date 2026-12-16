import Q484.Smooth.FullColumn
import Q484.Compression.ProductMatrix

namespace Q484.Smooth

open Q484.Compression

variable {R Λ : Type*} [Fintype R] [DecidableEq R] [Fintype Λ] [DecidableEq Λ]
    {n : ℕ} (J : ℕ) (a : R → Λ → (Fin n → ℤ) →+ ℂ) (b : R → (Fin n → ℤ) →+ ℂ)

noncomputable def prodOrbit (x : Fin n → ℤ) :
    Matrix (R → Fin J × Λ) (R → Fin J × Λ) ℂ :=
  piMatrix (X := fun _ : R => Fin J × Λ) (Y := fun _ : R => Fin J × Λ)
    (fun j => fullAction J (a j) (b j) x)

theorem prodOrbit_add (x y : Fin n → ℤ) :
    prodOrbit J a b (x + y) = prodOrbit J a b x * prodOrbit J a b y := by
  unfold prodOrbit
  rw [piMatrix_mul]
  simp only [fullAction_add]

theorem prodOrbit_zero : prodOrbit J a b 0 = 1 := by
  simp only [prodOrbit, fullAction_zero]
  exact piMatrix_one (fun _ : R => Fin J × Λ)

theorem prodOrbit_column (x z : Fin n → ℤ) :
    (prodOrbit J a b x).mulVec (fun i => ∏ j, fullColumn J (a j) (b j) z (i j)) =
      fun i => ∏ j, fullColumn J (a j) (b j) (z - x) (i j) := by
  funext i
  have h (j : R) : fullColumn J (a j) (b j) (z - x) (i j) =
      ∑ k, fullAction J (a j) (b j) x (i j) k * fullColumn J (a j) (b j) z k :=
    congrFun (fullAction_column J (a j) (b j) x z).symm (i j)
  simp_rw [h]
  rw [Fintype.prod_sum (fun j (k : Fin J × Λ) =>
    fullAction J (a j) (b j) x (i j) k * fullColumn J (a j) (b j) z k)]
  simp only [Matrix.mulVec, dotProduct, prodOrbit, piMatrix_apply, Finset.prod_mul_distrib]

end Q484.Smooth

import Q484.Spectral.GaugeChain

namespace Q484.Spectral
open scoped Classical

variable {ι X Y : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem transferSum {n : ℕ} (f : (Fin (n+1) → ι) → ℂ) :
    ∑ v, f v = ∑ u : ι, ∑ v : Fin n → ι, f (Fin.cons u v) := by
  let e : (ι × (Fin n → ι)) ≃ (Fin (n+1) → ι) := {
    toFun := fun p => Fin.cons p.1 p.2
    invFun := fun v => (v 0, Fin.tail v)
    left_inv := by intro p; ext <;> simp [Fin.tail]
    right_inv := by intro v; funext i; cases i using Fin.cases <;> simp [Fin.tail] }
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  rfl

/-- Internal states are listed from the output back to the input. -/
noncomputable def transferWeight (A : ℕ → Matrix ι ι ℂ) (R : Matrix ι X ℂ)
    (x : X) : (n : ℕ) → (Fin (n+1) → ι) → ℂ
  | 0, v => R (v 0) x
  | n+1, v => A n (v 0) (v 1) * transferWeight A R x n (Fin.tail v)

theorem transferPath (A : ℕ → Matrix ι ι ℂ) (R : Matrix ι X ℂ) (x : X)
    (n : ℕ) (u : ι) :
    (gaugeProduct A n * R) u x =
      ∑ v : Fin n → ι, transferWeight A R x n (Fin.cons u v) := by
  induction n generalizing u with
  | zero => simp [gaugeProduct, transferWeight]
  | succ n ih =>
    rw [gaugeProduct, Matrix.mul_assoc, Matrix.mul_apply, transferSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [transferWeight, Fin.tail]

theorem transferPathEndpoints (A : ℕ → Matrix ι ι ℂ) (R : Matrix ι X ℂ)
    (L : Matrix Y ι ℂ) (x : X) (y : Y) (n : ℕ) :
    (L * gaugeProduct A n * R) y x =
      ∑ v : Fin (n+1) → ι, L y (v 0) * transferWeight A R x n v := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, transferSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transferPath, Finset.mul_sum]
  simp

end Q484.Spectral

import Mathlib

namespace Q484.Local
open MvPolynomial

private theorem original_mul_size {F K I J L : Type*} [Field F] [NormedField K]
    [Fintype J] (σ : F →+* K)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (A : Matrix I J F) (B : Matrix J L F) (a b : ℝ)
    (ha : ∀ i j, ‖σ (A i j)‖ ≤ (2 : ℝ) ^ a)
    (hb : ∀ i j, ‖σ (B i j)‖ ≤ (2 : ℝ) ^ b) (i : I) (j : L) :
    ‖σ ((A * B) i j)‖ ≤ (2 : ℝ) ^ (a + b) := by
  classical
  rw [Matrix.mul_apply, map_sum, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  suffices ∀ s : Finset J, ‖∑ k ∈ s, σ (A i k * B k j)‖ ≤
      (2 : ℝ) ^ a * (2 : ℝ) ^ b from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, norm_zero]; positivity
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, map_mul]
    refine (ultra _ _).trans (max_le ?_ ih)
    rw [norm_mul]
    exact mul_le_mul (ha i k) (hb k j) (norm_nonneg _) (by positivity)

/-- The original letter is a product over the base field. At the receiving
place its middle factor is given by a polynomial evaluated on the chart.
The bound has no dependence on either internal matrix dimension. -/
theorem original_shift_size {F I J L V T Shift : Type*} [Field F]
    [Fintype J] [Fintype L] (K : V → Type*) [∀ v, NormedField (K v)]
    (σ : ∀ v, F →+* K v)
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (Ashift : Shift → Matrix I I F)
    (D : Shift → Matrix I J F) (B : Shift → Matrix J L F) (e : Shift → Matrix L I F)
    (factor : ∀ u, Ashift u = D u * B u * e u)
    (P : ∀ v, Shift → Matrix J L (MvPolynomial T (K v))) (x : ∀ v, T → K v)
    (value : ∀ v u i j, σ v (B u i j) = eval (x v) (P v u i j))
    (d b r m : ℝ) (cost : d + b + r ≤ m)
    (hd : ∀ v u i j, ‖σ v (D u i j)‖ ≤ (2 : ℝ) ^ d)
    (hb : ∀ v u i j, ‖eval (x v) (P v u i j)‖ ≤ (2 : ℝ) ^ b)
    (he : ∀ v u i j, ‖σ v (e u i j)‖ ≤ (2 : ℝ) ^ r) :
    ∀ v u i j, ‖σ v (Ashift u i j)‖ ≤ (2 : ℝ) ^ m := by
  intro v u i j
  rw [factor u]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) cost)
  refine original_mul_size (σ v) (ultra v) _ _ _ _ ?_ (he v u) i j
  exact original_mul_size (σ v) (ultra v) (D u) (B u) d b (hd v u)
    (fun k l => by rw [value]; exact hb v u k l)

end Q484.Local

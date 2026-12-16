import Q484.Smooth.KSlice

namespace Q484.Smooth

variable {K I J S W : Type*} [Field K] [Fintype I] [DecidableEq I]

private theorem sliceMulSize {P Q : Type*} (L : Matrix P I K) (M : Matrix I Q K)
    (τ : K →+* ℂ) {a b : ℝ} (ha : 0 ≤ a)
    (hl : ∀ i j, ‖τ (L i j)‖ ≤ a) (hr : ∀ i j, ‖τ (M i j)‖ ≤ b)
    (i : P) (j : Q) :
    ‖τ ((L * M) i j)‖ ≤ (Fintype.card I : ℝ) * (a * b) := by
  rw [Matrix.mul_apply, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : I, a * b := by
      apply Finset.sum_le_sum
      intro k _
      rw [map_mul, norm_mul]
      exact mul_le_mul (hl i k) (hr k j) (norm_nonneg _) ha
    _ = _ := by simp [nsmul_eq_mul]

theorem sliceInput_size (A : S → Matrix I I K) (input : Matrix I J K)
    (τ : K →+* ℂ) {a b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ t i j, ‖τ (A t i j)‖ ≤ b) (hi : ∀ i j, ‖τ (input i j)‖ ≤ a)
    (v : List S) :
    ∀ i j, ‖τ (((v.map A).prod * input) i j)‖ ≤
      (Fintype.card I : ℝ)^v.length * a * b^v.length := by
  induction v with
  | nil => simpa using hi
  | cons t v ih =>
    intro i j
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, List.length_cons]
    refine (sliceMulSize (A t) ((v.map A).prod * input) τ hb (hs t) ih i j).trans ?_
    rw [pow_succ, pow_succ b]
    exact le_of_eq (by ring)

theorem sliceK_size (A : S → Matrix I I K) (word : W → List S)
    (out : Matrix J I K) (input : Matrix I J K)
    (τ : K →+* ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : ∀ t i j, ‖τ (A t i j)‖ ≤ b)
    (ho : ∀ i j, ‖τ (out i j)‖ ≤ a) (hi : ∀ i j, ‖τ (input i j)‖ ≤ a)
    (x : W × J × J) :
    ‖τ (sliceK A word out input x)‖ ≤
      (Fintype.card I : ℝ)^((word x.1).length+1) * a^2 * b^(word x.1).length := by
  unfold sliceK
  rw [Matrix.mul_assoc]
  refine (sliceMulSize out (((word x.1).map A).prod * input) τ ha ho
    (sliceInput_size A input τ hb hs hi (word x.1)) x.2.1 x.2.2).trans ?_
  rw [pow_succ]
  exact le_of_eq (by ring)

end Q484.Smooth

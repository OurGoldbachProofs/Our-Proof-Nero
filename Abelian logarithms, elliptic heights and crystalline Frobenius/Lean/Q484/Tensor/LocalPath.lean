import Q484.Tensor.PolynomialPath

namespace Q484.Tensor
open MvPolynomial

variable {I J V K : Type*} [NormedField K]

def localPair (B δ : ℝ) (a b : K) : Prop :=
  ‖a‖ ≤ B ∧ ‖b‖ ≤ B ∧ ‖a - b‖ ≤ δ

private theorem localPairSum (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (s : Finset I) (a b : I → K) {B δ : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (h : ∀ k, localPair B δ (a k) (b k)) :
    localPair B δ (∑ k ∈ s, a k) (∑ k ∈ s, b k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [localPair, hB, hd]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    refine ⟨(ultra _ _).trans (max_le (h k).1 ih.1),
      (ultra _ _).trans (max_le (h k).2.1 ih.2.1), ?_⟩
    rw [add_sub_add_comm]
    exact (ultra _ _).trans (max_le (h k).2.2 ih.2.2)

private theorem localPairMul (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {a b c e : K} {B δ : ℝ} {n : ℕ} (hB : 0 ≤ B)
    (h : localPair B δ a b) (g : localPair (B ^ (n+1)) (δ * B ^ n) c e) :
    localPair (B ^ (n+1+1)) (δ * B ^ (n+1)) (a*c) (b*e) := by
  unfold localPair
  rw [norm_mul, norm_mul, pow_succ B (n+1), mul_comm (B ^ (n+1)) B]
  refine ⟨mul_le_mul h.1 g.1 (norm_nonneg _) hB,
    mul_le_mul h.2.1 g.2.1 (norm_nonneg _) hB, ?_⟩
  rw [show a*c-b*e = (a-b)*c + b*(c-e) by ring]
  refine (ultra _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul h.2.2 g.1 (norm_nonneg _) ((norm_nonneg _).trans h.2.2)
  · rw [norm_mul, pow_succ, ← mul_assoc, mul_comm (δ * B ^ n)]
    exact mul_le_mul h.2.1 g.2.2 (norm_nonneg _) hB

variable [Fintype I] [DecidableEq I]

/-- Each path contains one terminal factor. The difference uses one
error and at most L.length other factors, independently of the width. -/
theorem localPathBounds (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (L : List (Matrix I I (MvPolynomial V K))) (D : Matrix I J (MvPolynomial V K))
    (R : List (Matrix I I K)) (E : Matrix I J K) (x : V → K)
    {B δ : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (h : List.Forall₂ (fun (A : Matrix I I K) (P : Matrix I I (MvPolynomial V K)) => ∀ i j, localPair B δ (A i j) (eval x (P i j))) R L)
    (he : ∀ i j, localPair B δ (E i j) (eval x (D i j))) (i : I) (j : J) :
    localPair (B ^ (L.length + 1)) (δ * B ^ L.length)
      ((R.prod * E) i j) (eval x ((L.prod * D) i j)) := by
  induction h generalizing i with
  | nil => simpa using he i j
  | cons ha _ ih =>
    rw [List.prod_cons, List.prod_cons, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_apply, Matrix.mul_apply, map_sum, List.length_cons]
    simp only [map_mul]
    apply localPairSum ultra _ _ _ (by positivity) (by positivity)
    intro k
    exact localPairMul ultra hB (ha i k) (ih k)

/-- Lines 778–809. The only local norm hypotheses concern single stations. -/
theorem localPathCartesian [CharZero K] [Fintype V] [DecidableEq V]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (L : List (Matrix I I (MvPolynomial V K))) (D : Matrix I J (MvPolynomial V K))
    (t d : ℕ) (hL : ∀ A ∈ L, ∀ i j, (A i j).totalDegree ≤ d)
    (hD : ∀ i j, (D i j).totalDegree ≤ d)
    (x : V → K) (nodes : V → Fin (t * ((L.length + 1) * d) + 1) → K)
    (hnodes : ∀ v, Function.Injective (nodes v))
    (R : List (Matrix I I K)) (E : Matrix I J K)
    {B δ : ℝ} (hB : 1 ≤ B) (hd : 0 ≤ δ)
    (h : List.Forall₂ (fun (A : Matrix I I K) (P : Matrix I I (MvPolynomial V K)) => ∀ i j, localPair B δ (A i j) (eval x (P i j))) R L)
    (he : ∀ i j, localPair B δ (E i j) (eval x (D i j)))
    (i : Fin t → I) (j : Fin t → J) :
    ‖pathTensor (R.prod * E) i j -
      ∑ a : V → Fin (t * ((L.length + 1) * d) + 1),
        pathTensor ((L.map (fun A => A.map (eval (fun v => nodes v (a v))))).prod *
          D.map (eval (fun v => nodes v (a v)))) i j *
        ∏ v, (Lagrange.basis Finset.univ (nodes v) (a v)).eval (x v)‖ ≤
      (δ * B ^ L.length) * (B ^ (L.length + 1)) ^ t := by
  have hb := zero_le_one.trans hB
  have H := localPathBounds ultra L D R E x hb hd h he
  exact polynomialPathCartesian ultra L D t d hL hD x nodes hnodes (R.prod * E)
    (one_le_pow₀ hB) (mul_nonneg hd (pow_nonneg hb _))
    (fun a b => (H a b).1) (fun a b => (H a b).2.1) (fun a b => (H a b).2.2) i j

end Q484.Tensor


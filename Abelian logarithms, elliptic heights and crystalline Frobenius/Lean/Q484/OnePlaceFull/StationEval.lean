import Q484.HeightGrid.MarkWordError

namespace Q484.OnePlaceFull
open Q484.HeightGrid MvPolynomial

variable {F K X V Ξ A : Type} [Field F] [NormedField K] [IsUltrametricDist K]
  [Fintype X] [DecidableEq X]

omit [IsUltrametricDist K] in
private theorem stationProdMap {R : Type} [CommRing R] (f : R →+* K)
    (letters : Ξ → Matrix X X R) (w : List Ξ) (i j : X) :
    f ((w.map letters).prod i j) = (w.map fun l => (letters l).map f).prod i j := by
  induction w generalizing i j with
  | nil => by_cases h : i = j <;> simp [h]
  | cons l w ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, map_sum, map_mul,
      ih, Matrix.map_apply]

set_option maxHeartbeats 1200000 in
theorem stationEval (embed : F →+* K) (x : V → K)
    (letters : Ξ → Matrix X X F) (poly : Ξ → Matrix X X (MvPolynomial V F))
    (indices : Finset ℕ) (coeff : A → ℕ → F) (digits : A → ℕ → List Ξ)
    (corr : A → Matrix X X F) (L : ℕ) (H δ : ℝ)
    (hH : 1 ≤ H) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hlen : ∀ t k, k ∈ indices → (digits t k).length ≤ L)
    (hw : ∀ t k, k ∈ indices → ‖embed (coeff t k)‖ ≤ H)
    (hc : ∀ t i j, ‖embed (corr t i j)‖ ≤ H)
    (hZ : ∀ l i j, ‖embed (letters l i j)‖ ≤ H)
    (he : ∀ l i j, ‖embed (letters l i j) - eval x (MvPolynomial.map embed (poly l i j))‖ ≤ δ) :
    let ops := (fun t => ∑ k ∈ indices, coeff t k • ((digits t k).map letters).prod) + corr
    let shift := (fun t => ∑ k ∈ indices, (C (coeff t k) : MvPolynomial V F) •
      ((digits t k).map poly).prod) + fun t => (corr t).map (C : F →+* MvPolynomial V F)
    (∀ a i j, ‖embed (ops a i j)‖ ≤ max (H*H^L) H) ∧
      ∀ a i j, ‖embed (ops a i j) - eval x (MvPolynomial.map embed (shift a i j))‖ ≤
        H*(δ*H^L) := by
  intro ops shift
  let f : MvPolynomial V F →+* K := (eval x).comp (MvPolynomial.map embed)
  have hf (a : F) : f (C a) = embed a := by simp [f]
  have h0 := zero_le_one.trans hH
  have hM : ∀ l i j, ‖(letters l).map embed i j‖ ≤ H := hZ
  have herr : ∀ l i j, ‖(letters l).map embed i j - (poly l).map f i j‖ ≤ δ := he
  have hD (l i j) : ‖(poly l).map f i j‖ ≤ H := by
    have h := IsUltrametricDist.norm_add_le_max ((letters l).map embed i j)
      (-((letters l).map embed i j - (poly l).map f i j))
    rw [norm_neg, ← sub_eq_add_neg, sub_sub_cancel] at h
    exact h.trans (max_le (hM l i j) ((herr l i j).trans (hd1.trans hH)))
  constructor
  · intro a i j
    simp only [ops, Pi.add_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_sum, map_mul, stationProdMap]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (hc a i j))
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro k hk
    rw [norm_mul]
    exact mul_le_mul (hw a k hk) ((mark_word_bound hH hM (digits a k) i j).trans
      (pow_le_pow_right₀ hH (hlen a k hk))) (norm_nonneg _) h0
  · intro a i j
    change ‖embed (ops a i j) - f (shift a i j)‖ ≤ _
    simp only [ops, shift, Pi.add_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, map_add, map_sum, map_mul, stationProdMap, hf,
      add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro k hk
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (hw a k hk) ((mark_word_error hH hd hM hD herr (digits a k) i j).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (hlen a k hk)) hd)) (norm_nonneg _) h0

#print axioms stationEval
end Q484.OnePlaceFull

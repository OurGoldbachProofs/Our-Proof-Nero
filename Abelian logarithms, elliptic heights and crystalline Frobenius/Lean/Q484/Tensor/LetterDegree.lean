import Q484.Tensor.FixedLetters

namespace Q484.Tensor
open MvPolynomial

variable {Fourier Proper Full Shift I T V F K R : Type*}
    [Field F] [Field K] [Fintype I] [CommRing R]

private theorem letter_mul_degree (φ : R →+* MvPolynomial V K)
    (A B : Matrix I I R) (d e : ℕ)
    (ha : ∀ i j, (φ (A i j)).totalDegree ≤ d)
    (hb : ∀ i j, (φ (B i j)).totalDegree ≤ e) (i j : I) :
    (φ ((A * B) i j)).totalDegree ≤ d + e := by
  rw [Matrix.mul_apply, map_sum]
  refine (totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun k _ => ?_)
  rw [map_mul]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (ha i k) (hb k j))

private theorem letter_pow_degree [DecidableEq I] (φ : R →+* MvPolynomial V K)
    (A : Matrix I I R) (d : ℕ)
    (ha : ∀ i j, (φ (A i j)).totalDegree ≤ d) (n : ℕ) :
    ∀ i j, (φ ((A ^ n) i j)).totalDegree ≤ n * d := by
  induction n with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact letter_mul_degree φ _ _ _ _ ih ha

theorem couplingPolynomial_map_degree [Fintype T] [DecidableEq I] (σ : F →+* K)
    (fourier proper : Matrix I I F) (full : T → Matrix I I F) (cut : ℕ)
    (H : T → MvPolynomial V F) (d : ℕ)
    (hh : ∀ t, (MvPolynomial.map σ (H t)).totalDegree ≤ d) (i j : I) :
    (MvPolynomial.map σ (eval₂Hom C H
      (couplingPolynomial fourier proper full cut i j))).totalDegree ≤ (cut - 1) * d := by
  let φ : MvPolynomial T F →+* MvPolynomial V K :=
    (MvPolynomial.map σ).comp (eval₂Hom C H)
  have hc (c : F) : (φ (C c)).totalDegree = 0 := by simp [φ]
  have hx (t : T) : (φ (X t)).totalDegree ≤ d := by
    simpa only [φ, RingHom.comp_apply, eval₂Hom_X'] using hh t
  let A : Matrix I I (MvPolynomial T F) :=
    proper.map C + ∑ t, (X t : MvPolynomial T F) •
      ((full t).map C : Matrix I I (MvPolynomial T F))
  have ha : ∀ k l, (φ (A k l)).totalDegree ≤ d := by
    intro k l
    simp only [A, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, map_add, map_sum]
    refine (totalDegree_add _ _).trans (max_le (by simp [hc]) ?_)
    refine (totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun t _ => ?_)
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
    refine (totalDegree_mul _ _).trans ?_
    rw [hc, add_zero]
    exact hx t
  unfold couplingPolynomial
  refine (letter_mul_degree φ _ _ 0 ((cut - 1) * d) ?_ ?_ i j).trans (by simp)
  · intro k l
    simp [hc]
  · intro k l
    rw [Matrix.sum_apply, map_sum]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun n hn => ?_)
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
    refine (totalDegree_mul _ _).trans ?_
    rw [hc, zero_add]
    have h := Finset.mem_range.mp hn
    exact (letter_pow_degree φ A d ha n k l).trans (Nat.mul_le_mul_right d (by omega))

theorem sampledLetter_map_degree [Fintype T] [DecidableEq I] (σ : F →+* K)
    (a : Fourier → Matrix I I F) (b : Proper → Matrix I I F)
    (fourier proper : Full → Matrix I I F) (full : Full → T → Matrix I I F)
    (cut : Full → ℕ) (H : T → MvPolynomial V F)
    (sample : Shift → Matrix I I (MvPolynomial V F))
    (correction lift : Shift → Matrix I I F) (d bound : ℕ)
    (hh : ∀ t, (MvPolynomial.map σ (H t)).totalDegree ≤ d)
    (hc : ∀ u, (cut u - 1) * d ≤ bound)
    (hs : ∀ u i j, (MvPolynomial.map σ (sample u i j)).totalDegree ≤ bound) :
    ∀ u i j, (MvPolynomial.map σ (sampledLetter a b
      (fun t => couplingPolynomial (fourier t) (proper t) (full t) (cut t))
      H sample correction lift u i j)).totalDegree ≤ bound := by
  intro u i j
  cases u with
  | fourier t => simp [sampledLetter]
  | proper t => simp [sampledLetter]
  | full t =>
    exact (couplingPolynomial_map_degree σ (fourier t) (proper t) (full t)
      (cut t) H d hh i j).trans (hc t)
  | shift t =>
    simp only [sampledLetter, Matrix.add_apply, map_add]
    refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (letter_mul_degree (MvPolynomial.map σ) (sample t)
      ((correction t).map C) bound 0 (hs t) ?_ i j).trans (by simp)
    intro k l
    simp

end Q484.Tensor

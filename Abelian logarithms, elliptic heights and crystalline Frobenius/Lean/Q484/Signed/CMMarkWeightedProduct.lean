import Q484.HeightGrid.MarkWeighted

namespace Q484.Signed
open Q484.HeightGrid MvPolynomial

variable {I J F K X : Type} [Field F] [NumberField F] [NormedField K]

structure CMMarkWeighted (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* K)
    (R : MarkParam I J → ℝ) (base N factor cut : ℕ) (rank : X → ℕ)
    (d p : ℕ) (A : ℝ) (u v : ℕ) (B : ℝ) (M : Matrix X X K) : Prop where
  zero : ∀ i j, rank i < rank j → M i j = 0
  entry : ∀ i j, rank j ≤ rank i → MatrixExpansion c φ R base N factor cut
    (d + u * (rank i - rank j)) (p + v * (rank i - rank j))
    (A * B ^ (rank i - rank j)) (Matrix.of fun _ _ : Unit => M i j)

variable {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K}
    {R : MarkParam I J → ℝ} {base N factor cut d p e q u v : ℕ}
    {rank : X → ℕ} {A A' B : ℝ} {M D : Matrix X X K}

theorem cm_mark_zero_entry (hA : 0 ≤ A) :
    MatrixExpansion c φ R base N factor cut d p A (Matrix.of fun _ _ : Unit => (0 : K)) := by
  let P : MarkSeries I J F Empty :=
    { terms := fun _ => ∅
      jet := fun _ i => i.elim
      index := fun _ i => i.elim }
  refine ⟨Empty, fun _ _ => P, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [P, MarkSeries.layer, markedLayer, Finset.sum_empty, map_zero, Matrix.of_apply]
    exact hasSum_zero
  · intro i j h
    simp only [P, MarkSeries.layer, markedLayer, Finset.sum_empty, map_zero, norm_zero]
    positivity
  · intro i j h t
    exact t.elim
  · intro i j h hh t
    exact t.elim
  · intro i j h hh t
    exact t.elim

variable [IsUltrametricDist K] [CompleteSpace K]

theorem CMMarkWeighted.add
    (hM : CMMarkWeighted c φ R base N factor cut rank d p A u v B M)
    (hD : CMMarkWeighted c φ R base N factor cut rank d p A u v B D)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    CMMarkWeighted c φ R base N factor cut rank d p A u v B (M + D) := by
  constructor
  · intro i j hij
    simp only [Matrix.add_apply, hM.zero i j hij, hD.zero i j hij, zero_add]
  · intro i j hij
    exact (hM.entry i j hij).add (hD.entry i j hij) (by positivity)

theorem CMMarkWeighted.mul [Fintype X]
    (hM : CMMarkWeighted c φ R base N factor cut rank d p A u v B M)
    (hD : CMMarkWeighted c φ R base N factor cut rank e q A' u v B D)
    (hR : ∀ i, 0 ≤ R i) (hA : 0 ≤ A) (hA' : 0 ≤ A') (hB : 0 ≤ B) :
    CMMarkWeighted c φ R base N factor cut rank (d+e) (p+q) (A*A') u v B (M * D) := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : rank i < rank k
    · rw [hM.zero i k h, zero_mul]
    · rw [hD.zero k j (by omega), mul_zero]
  · intro i j hij
    let P (k : X) := Matrix.of fun _ _ : Unit => M i k * D k j
    have he : (Matrix.of fun _ _ : Unit => (M * D) i j) = ∑ k, P k := by
      ext a b : 1
      simp only [P, Matrix.sum_apply, Matrix.of_apply, Matrix.mul_apply]
    rw [he]
    refine MatrixExpansion.sum (M := P) Finset.univ ?_ (by positivity)
    intro k
    by_cases hik : rank k ≤ rank i
    · by_cases hkj : rank j ≤ rank k
      · have ht := (hM.entry i k hik).mul (hD.entry k j hkj) hR (by positivity) (by positivity)
        have hm : P k = (Matrix.of fun _ _ : Unit => M i k) *
            (Matrix.of fun _ _ : Unit => D k j) := by
          ext a b : 1
          simp [P, Matrix.mul_apply]
        rw [hm]
        have hr : rank i - rank j = (rank i - rank k) + (rank k - rank j) := by omega
        apply ht.mono
        · rw [hr, Nat.mul_add]
          omega
        · rw [hr, Nat.mul_add]
          omega
        · rw [hr, pow_add]
          exact le_of_eq (by ring)
      · simp only [P, hD.zero k j (lt_of_not_ge hkj), mul_zero]
        exact cm_mark_zero_entry (by positivity)
    · simp only [P, hM.zero i k (lt_of_not_ge hik), zero_mul]
      exact cm_mark_zero_entry (by positivity)

end Q484.Signed



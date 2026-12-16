import Q484.Signed.CMMarkWeightedProduct

namespace Q484.Signed
open Q484.HeightGrid MvPolynomial

variable {I J F K X L : Type} [Field F] [NumberField F]
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K}
    {R : MarkParam I J → ℝ} {base N factor cut d p e q u v : ℕ}
    {rank : X → ℕ} {A B C : ℝ}

theorem CMMarkWeighted.mono {M : Matrix X X K}
    (hM : CMMarkWeighted c φ R base N factor cut rank d p A u v B M)
    (hd : d ≤ e) (hp : p ≤ q) (hA : A ≤ C) (hB : 0 ≤ B) :
    CMMarkWeighted c φ R base N factor cut rank e q C u v B M := by
  refine ⟨hM.zero, ?_⟩
  intro i j hij
  exact (hM.entry i j hij).mono (Nat.add_le_add_right hd _) (Nat.add_le_add_right hp _)
    (mul_le_mul_of_nonneg_right hA (pow_nonneg hB _))

theorem CMMarkWeighted.sum {M : L → Matrix X X K} (s : Finset L)
    (hM : ∀ l, CMMarkWeighted c φ R base N factor cut rank d p A u v B (M l))
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    CMMarkWeighted c φ R base N factor cut rank d p A u v B (∑ l ∈ s, M l) := by
  constructor
  · intro i j hij
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun l _ => (hM l).zero i j hij
  · intro i j hij
    have eq : (Matrix.of fun _ _ : Unit => (∑ l ∈ s, M l) i j) =
        ∑ l ∈ s, Matrix.of fun _ _ : Unit => M l i j := by
      ext a b : 1
      simp only [Matrix.sum_apply, Matrix.of_apply]
    rw [eq]
    exact MatrixExpansion.sum s (fun l => (hM l).entry i j hij) (by positivity)

theorem CMMarkWeighted.word [Fintype X] [DecidableEq X]
    {M : L → Matrix X X K} {D : Matrix X X K}
    (hM : ∀ l, CMMarkWeighted c φ R base N factor cut rank d p A u v B (M l))
    (hD : CMMarkWeighted c φ R base N factor cut rank e q C u v B D)
    (hR : ∀ i, 0 ≤ R i) (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ B) (w : List L) :
    CMMarkWeighted c φ R base N factor cut rank (w.length*d+e) (w.length*p+q)
      (A^w.length*C) u v B ((w.map M).prod * D) := by
  induction w with
  | nil => simpa using hD
  | cons l w ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, Matrix.mul_assoc]
    rw [Nat.succ_mul, Nat.succ_mul, pow_succ',
      show w.length*d+d+e = d+(w.length*d+e) by omega,
      show w.length*p+p+q = p+(w.length*p+q) by omega, mul_assoc]
    exact (hM l).mul ih hR hA (by positivity) hB

end Q484.Signed

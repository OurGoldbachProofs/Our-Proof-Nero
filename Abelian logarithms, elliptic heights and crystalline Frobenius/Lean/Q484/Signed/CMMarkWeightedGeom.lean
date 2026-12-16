import Q484.Signed.CMMarkWeightedProduct
import Q484.HeightGrid.MarkConstant

namespace Q484.Signed
open Q484.HeightGrid MvPolynomial

variable {I J F K X : Type} [Field F] [NumberField F] [NormedField K]
    [Nonempty (MarkParam I J)] [DecidableEq X] [CompleteSpace K] [IsUltrametricDist K]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K}
    {R : MarkParam I J → ℝ} {base N factor cut u v : ℕ}
    {rank : X → ℕ} {B : ℝ} {P : Matrix X X K}

theorem CMMarkWeighted.one (hB : 0 ≤ B) :
    CMMarkWeighted c φ R base N factor cut rank 0 0 1 u v B (1 : Matrix X X K) := by
  constructor
  · intro i j lt
    have ne : i ≠ j := fun h => lt.ne (congrArg rank h)
    simp [Matrix.one_apply,ne]
  · intro i j _
    by_cases he : i = j
    · subst j
      simp only [Nat.sub_self,mul_zero,add_zero,pow_zero,mul_one,Matrix.one_apply,ite_true]
      let σ : F →+* K := φ.comp C
      have eq : (Matrix.of fun _ _ : Unit => (1 : K)) =
          (Matrix.of fun _ _ : Unit => (1 : F)).map σ := by
        ext i j : 1
        simp
      rw [eq]
      refine MatrixExpansion.constant c φ R σ (fun _ => rfl) _ (Nat.zero_le _) (Nat.zero_le _)
        zero_le_one ?_ ?_
      · intro i j
        exact ⟨1,by simp⟩
      · intro i j
        simp
    · rw [Matrix.one_apply,if_neg he]
      exact cm_mark_zero_entry (by positivity)

variable [Fintype X]

theorem CMMarkWeighted.pow (hP : CMMarkWeighted c φ R base N factor cut rank 0 0 1 u v B P)
    (hR : ∀ i, 0 ≤ R i) (hB : 0 ≤ B) (n : ℕ) :
    CMMarkWeighted c φ R base N factor cut rank 0 0 1 u v B (P^n) := by
  induction n with
  | zero => rw [pow_zero]; exact CMMarkWeighted.one hB
  | succ n ih =>
    rw [pow_succ]
    simpa only [zero_add,one_mul] using ih.mul hP hR zero_le_one zero_le_one hB

theorem CMMarkWeighted.geom (hP : CMMarkWeighted c φ R base N factor cut rank 0 0 1 u v B P)
    (hR : ∀ i, 0 ≤ R i) (hB : 0 ≤ B) (n : ℕ) :
    CMMarkWeighted c φ R base N factor cut rank 0 0 1 u v B
      (∑ k ∈ Finset.range (n+1), P^k) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one,pow_zero]
    exact CMMarkWeighted.one hB
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (hP.pow hR hB (n+1)) zero_le_one hB

end Q484.Signed

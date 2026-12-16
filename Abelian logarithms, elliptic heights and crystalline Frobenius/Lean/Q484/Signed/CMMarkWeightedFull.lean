import Q484.Signed.CMMarkWeightedProduct
import Q484.Signed.CMMarkGlobalBlocks
import Q484.HeightGrid.MarkCombine

namespace Q484.Signed
open Q484.HeightGrid Q484.Smooth MvPolynomial
open scoped Classical

variable {I J F K X : Type} [Field F] [NumberField F] [NormedField K]
    [CompleteSpace K] [IsUltrametricDist K]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut d p u v n : ℕ} {A B : ℝ} {rank : X → ℕ} {M : Matrix X X K}

theorem CMMarkWeighted.full (h : CMMarkWeighted c φ R base N factor cut rank d p A u v B M)
    (hB : 1 ≤ B) (hr : ∀ i, rank i ≤ n) :
    MatrixExpansion c φ R base N factor cut (d+u*n) (p+v*n) (A*B^n) M := by
  have hA (i : X) : 0 ≤ A := by
    obtain ⟨T,P,_,hn,_⟩ := h.entry i i le_rfl
    simpa using (norm_nonneg _).trans (hn () () 0)
  let col (i j : X) := if rank j ≤ rank i then j else i
  let D : (X × X × Bool) → Matrix Unit Unit K :=
    fun t => Matrix.of fun _ _ => M t.1 (col t.1 t.2.1)
  have hD : ∀ t, MatrixExpansion c φ R base N factor cut (d+u*n) (p+v*n) (A*B^n) (D t) := by
    rintro ⟨i,j,b⟩
    have hj : rank (col i j) ≤ rank i := by
      unfold col
      split
      · assumption
      · exact le_rfl
    have hd : rank i - rank (col i j) ≤ n := (Nat.sub_le _ _).trans (hr i)
    exact (h.entry i (col i j) hj).mono
      (Nat.add_le_add_left (Nat.mul_le_mul_left u hd) d)
      (Nat.add_le_add_left (Nat.mul_le_mul_left v hd) p)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hd) (hA i))
  obtain ⟨T,P,hs,hn,hg,hd,hi⟩ := cm_mark_global_blocks D hD
  let a := fun (i j : X) => ((i,j,true), ())
  let b := fun (i j : X) => ((i,j,decide (rank j ≤ rank i)), ())
  refine ⟨T, fun i j => P (a i j) (b i j), ?_, fun i j => hn (a i j) (b i j),
    fun i j => hg (a i j) (b i j), fun i j => hd (a i j) (b i j),
    fun i j => hi (a i j) (b i j)⟩
  intro i j
  have he : M i j = globalBlocks D (a i j) (b i j) := by
    by_cases e : rank j ≤ rank i
    · simp [globalBlocks, Matrix.blockDiagonal_apply, a, b, D, col, e]
    · simp [globalBlocks, Matrix.blockDiagonal_apply, a, b, e, h.zero i j (lt_of_not_ge e)]
  rw [he]
  exact hs (a i j) (b i j)

end Q484.Signed

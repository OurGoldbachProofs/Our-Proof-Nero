import Q484.Signed.CMMarkGlobalBlocks

namespace Q484.Signed
open Q484.HeightGrid Q484.Smooth MvPolynomial

variable {F K I J : Type} [Field F] [NumberField F] [NormedField K]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut deg j : ℕ} {B : ℝ}

theorem cm_mark_scalar_diagonal (X : Type) [DecidableEq X] (z : K)
    (h : MatrixExpansion c φ R base N factor cut deg j B (Matrix.of fun (_ _ : Unit) => z)) :
    MatrixExpansion c φ R base N factor cut deg j B (z • (1 : Matrix X X K)) := by
  let D : X → Matrix Unit Unit K := fun _ => Matrix.of fun _ _ => z
  obtain ⟨T,P,hs,hn,hg,hd,hi⟩ := cm_mark_global_blocks D (fun _ => h)
  refine ⟨T, fun r s => P (r,()) (s,()), ?_, fun r s => hn (r,()) (s,()),
    fun r s => hg (r,()) (s,()), fun r s => hd (r,()) (s,()),
    fun r s => hi (r,()) (s,())⟩
  intro r s
  have eq : (z • (1 : Matrix X X K)) r s = globalBlocks D (r,()) (s,()) := by
    by_cases he : r = s <;>
      simp [globalBlocks, Matrix.blockDiagonal_apply, D, he, Matrix.one_apply]
  rw [eq]
  exact hs (r,()) (s,())

end Q484.Signed

import Q484.Signed.CMMarkGlobalBlocks
import Q484.Signed.CMMarkConvolution

namespace Q484.Signed
open Q484.HeightGrid Q484.Smooth MvPolynomial
open scoped Classical

variable {F K I J : Type} [Field F] [NumberField F] [NormedField K]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut deg j d : ℕ} {B : ℝ}

theorem cm_mark_jet_of_entries (S : Finset (Fin d → ℕ))
    (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (a : (Fin d → ℕ) → K)
    (h : ∀ t ∈ S, MatrixExpansion c φ R base N factor cut deg j B
      (Matrix.of fun (_ _ : Unit) => a t)) :
    MatrixExpansion c φ R base N factor cut deg j B (cmJetMatrix S a) := by
  let D : (↥S × Bool) → Matrix Unit Unit K := fun t => Matrix.of fun _ _ => a t.1.val
  have hD : ∀ t, MatrixExpansion c φ R base N factor cut deg j B (D t) :=
    fun t => h _ t.1.property
  obtain ⟨T,P,hs,hn,hg,hd,hi⟩ := cm_mark_global_blocks D hD
  let diff : ↥S → ↥S → ↥S := fun r s =>
    ⟨r.val - s.val, hS _ r.property _ tsub_le_self⟩
  let u := fun r s => ((diff r s, true), ())
  let v := fun r s => ((diff r s, decide (s.val ≤ r.val)), ())
  refine ⟨T, fun r s => P (u r s) (v r s), ?_, fun r s => hn (u r s) (v r s),
    fun r s => hg (u r s) (v r s), fun r s => hd (u r s) (v r s),
    fun r s => hi (u r s) (v r s)⟩
  intro r s
  have eq : cmJetMatrix S a r s = globalBlocks D (u r s) (v r s) := by
    by_cases he : s.val ≤ r.val <;>
      simp [cmJetMatrix, globalBlocks, Matrix.blockDiagonal_apply, u, v, D, diff, he]
  rw [eq]
  exact hs (u r s) (v r s)

end Q484.Signed

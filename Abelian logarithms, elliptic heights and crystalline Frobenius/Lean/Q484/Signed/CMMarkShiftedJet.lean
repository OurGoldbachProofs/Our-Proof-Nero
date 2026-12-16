import Q484.Signed.CMMarkGlobalBlocks
import Q484.Arch.ShiftedJet

namespace Q484.Signed
open Q484.Arch Q484.HeightGrid Q484.Smooth MvPolynomial

variable {Λ Y F K L I J : Type} [DecidableEq Λ] [Field F] [NumberField F]
    [NormedField K] [Field L]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut deg j d : ℕ} {B : ℝ}

theorem cm_mark_shifted_jet (S : Finset (Fin d → ℕ)) (e : Y ≃ Λ × ↥S)
    (p : Equiv.Perm Λ) (a : Λ → (Fin d → ℕ) → K)
    (D : Λ → Matrix ↥S ↥S K)
    (hD : ∀ i (r s : ↥S), D i r s = if s.val ≤ r.val then a i (r.val - s.val) else 0)
    (h : ∀ i, MatrixExpansion c φ R base N factor cut deg j B (D i)) :
    MatrixExpansion c φ R base N factor cut deg j B (shiftedJet S e p a) := by
  let f : Y → Λ × ↥S := fun y => (p.symm (e y).1, (e y).2)
  have he (y x : Y) : shiftedJet S e p a y x = globalBlocks D (f y) (e x) := by
    by_cases ht : (e y).1 = p (e x).1
    · simp [shiftedJet, globalBlocks, Matrix.blockDiagonal_apply, f, ht, hD]
    · have hn : p.symm (e y).1 ≠ (e x).1 := fun z => ht (p.symm_apply_eq.mp z)
      simp [shiftedJet, globalBlocks, Matrix.blockDiagonal_apply, f, ht, hn, Ne.symm hn]
  obtain ⟨T,P,hs,hn,hg,hd,hi⟩ := cm_mark_global_blocks D h
  refine ⟨T, fun y x => P (f y) (e x), ?_, fun y x => hn (f y) (e x),
    fun y x => hg (f y) (e x), fun y x => hd (f y) (e x), fun y x => hi (f y) (e x)⟩
  intro y x
  rw [he]
  exact hs (f y) (e x)

theorem cm_mark_shifted_jet_map (S : Finset (Fin d → ℕ)) (e : Y ≃ Λ × ↥S)
    (p : Equiv.Perm Λ) (a : Λ → (Fin d → ℕ) → L)
    (D : Λ → Matrix ↥S ↥S L) (σ : L →+* K)
    (hD : ∀ i (r s : ↥S), D i r s = if s.val ≤ r.val then a i (r.val - s.val) else 0)
    (h : ∀ i, MatrixExpansion c φ R base N factor cut deg j B ((D i).map σ)) :
    MatrixExpansion c φ R base N factor cut deg j B ((shiftedJet S e p a).map σ) := by
  have he : (shiftedJet S e p a).map σ = shiftedJet S e p (fun i t => σ (a i t)) := by
    ext y x : 1
    simp [shiftedJet, apply_ite σ]
  rw [he]
  apply cm_mark_shifted_jet S e p _ (fun i => (D i).map σ) _ h
  intro i r s
  simp [hD, apply_ite σ]

end Q484.Signed

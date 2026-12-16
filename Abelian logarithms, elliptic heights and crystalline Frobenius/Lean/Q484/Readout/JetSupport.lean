import Q484.Readout.RowOrbitLetter

namespace Q484.Readout
open Q484.Arch

variable {σ F X Y : Type} [Field F] [DecidableEq X] {d : ℕ}
    {S : Finset (Fin d → ℕ)} {idx : Y ≃ X × ↥S} {p : Equiv.Perm X}
    {i : F} {bits D : ℕ} {rad : X → (F →+* ℂ) → ℝ}
    {z : X → (F →+* ℂ) → (Fin d → ℂ) → σ → ℂ} {U : Matrix Y Y F}

theorem jetPresentation.offSource (h : jetPresentation S idx p i bits D rad z U)
    (y x : Y) (hne : (idx y).1 ≠ p (idx x).1) : U y x = 0 := by
  obtain ⟨a, q, rfl, _⟩ := h
  simp [shiftedJet, hne]

theorem jetPresentation.shift (h : jetPresentation S idx 1 i bits D rad z U)
    (p : Equiv.Perm X) :
    jetPresentation S idx p i bits D rad z
      (U.submatrix (fun y => idx.symm (p.symm (idx y).1, (idx y).2)) id) := by
  obtain ⟨a, q, rfl, hq⟩ := h
  refine ⟨a,q,?_,hq⟩
  ext y x
  simp [Matrix.submatrix,shiftedJet,Equiv.symm_apply_eq]

end Q484.Readout

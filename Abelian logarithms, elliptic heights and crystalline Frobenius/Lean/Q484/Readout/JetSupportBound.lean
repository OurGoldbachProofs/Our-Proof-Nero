import Q484.Readout.RowOrbitBound

namespace Q484.Readout
open Q484.Arch

variable {σ F X Y : Type} [Field F] [DecidableEq X] {d : ℕ}
    {S : Finset (Fin d → ℕ)} {idx : Y ≃ X × ↥S} {p : Equiv.Perm X}
    {i : F} {bits D : ℕ} {rad : X → (F →+* ℂ) → ℝ}
    {z : X → (F →+* ℂ) → (Fin d → ℂ) → σ → ℂ} {U : Matrix Y Y F} {A : ℝ}

theorem jetPresentationBound.offSource (h : jetPresentationBound S idx p i bits D rad z U A)
    (y x : Y) (hne : (idx y).1 ≠ p (idx x).1) : U y x = 0 := by
  obtain ⟨a, q, rfl, _⟩ := h
  simp [shiftedJet, hne]

theorem jetPresentationBound.shift (h : jetPresentationBound S idx 1 i bits D rad z U A)
    (p : Equiv.Perm X) :
    jetPresentationBound S idx p i bits D rad z
      (U.submatrix (fun y => idx.symm (p.symm (idx y).1, (idx y).2)) id) A := by
  obtain ⟨a, q, rfl, hq⟩ := h
  refine ⟨a,q,?_,hq⟩
  ext y x
  simp [Matrix.submatrix,shiftedJet,Equiv.symm_apply_eq]

theorem jetPresentationBound.mono (h : jetPresentationBound S idx p i bits D rad z U A)
    {B : ℝ} (hab : A ≤ B) : jetPresentationBound S idx p i bits D rad z U B := by
  obtain ⟨a,q,he,hd,hc,hq⟩ := h
  exact ⟨a,q,he,hd,fun ψ j => (hc ψ j).trans hab,hq⟩

end Q484.Readout


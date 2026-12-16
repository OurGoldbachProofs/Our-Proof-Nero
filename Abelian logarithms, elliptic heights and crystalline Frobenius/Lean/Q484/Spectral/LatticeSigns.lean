import Q484.Spectral.LatticeCellDraw

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {r R n : ℕ} {A : Type} {P : A → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
  (w : ∀ i : Fin n, nodeDraw (latticeStop c seq) (fun e => ZMod (P e.1).m) i)

abbrev latticeSignLeg := Σ i : Fin n, nodeInputs (latticeStop c seq) i

def latticeSignAt (f : latticeEdgeAssignment P) (l : latticeSignLeg c seq) : Bool :=
  (w l.1).2 l.2 (f l.2.val)

/-- The sign of a receiving leg is evaluated on its word before permutation. -/
def latticeSignBits (_ : latticeInputs (chamberPorts P c))
    (x : latticeWords (chamberPorts P c)) (y : latticeLegs (chamberPorts P c)) :
    latticeSignLeg c seq → Bool :=
  latticeSignAt c seq w ((latticeEdgeWords P c (latticeCellPerm c seq w)).symm (x,y))

variable [Fintype A]

theorem latticeSigns (f : latticeEdgeAssignment P) :
    (∏ i, legSign (w i).2 (fun e => f e.val)) =
      ∏ l : latticeSignLeg c seq, if latticeSignAt c seq w f l then (-1 : ℂ) else 1 := by
  rw [Fintype.prod_sigma]
  rfl

theorem latticeSignBits_product (f : latticeEdgeAssignment P)
    (input : latticeInputs (chamberPorts P c)) :
    let words := latticeEdgeWords P c (latticeCellPerm c seq w) f
    (∏ i, legSign (w i).2 (fun e => f e.val)) =
      ∏ l : latticeSignLeg c seq,
        if latticeSignBits c seq w input words.1 words.2 l then (-1 : ℂ) else 1 := by
  intro words
  simpa only [latticeSignBits, words, Prod.mk.eta, Equiv.symm_apply_apply] using
    latticeSigns c seq w f

end
end Q484.Spectral

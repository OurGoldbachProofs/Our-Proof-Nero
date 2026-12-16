import Q484.Spectral.LatticeCellPorts
import Q484.Spectral.SweepLocalNorm

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive

variable {r R n : ℕ} {A : Type} {P : A → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g)

abbrev cellRows := ∀ a, ↥((P a).sites.erase (c.star a)) → ZMod (P a).m

variable [Fintype A]

def latticeCellMatrix : Matrix (cellRows c) (∀ a, ZMod (P a).m) ℂ :=
  fun x y => ∏ a, ∏ j, portGate (x a j = y a)

theorem latticeCellMatrix_entry (word : latticeWords (chamberPorts P c))
    (legs : latticeLegs (chamberPorts P c)) (t : LatticeCell r R) :
    latticeCellMatrix c
      (fun a j => legs a t.1 (cellCheck (Finset.mem_erase.mp j.property).2 t.2) j)
      (fun a => word a t.1 (cellCheck (c.mem a) t.2)) =
      latticeCellY (chamberPorts P c) word legs t := rfl

theorem latticeCellMatrix_signed : signedSweepColumns (latticeCellMatrix c) := by
  intro y
  refine ⟨fun a _ => y a, Or.inl ?_, ?_⟩
  · simp [latticeCellMatrix, portGate]
  · intro x hx
    simp only [latticeCellMatrix, prod_portGate]
    exact if_neg (fun h => hx (funext fun a => funext (h a)))

variable (seq : Fin n ≃ SweepNode P)
  (k : Fin (R ^ 3)) (o : Fin r → Fin R)

def latticeCellReindex (V : Matrix (cellRows c) (∀ a, ZMod (P a).m) ℂ) :=
  V.submatrix (latticeCellOutputWords c seq k o).symm (latticeCellInputWords c seq k o).symm

theorem latticeCellReindex_signed (V : Matrix (cellRows c) (∀ a, ZMod (P a).m) ℂ)
    (h : signedSweepColumns V) : signedSweepColumns (latticeCellReindex c seq k o V) := by
  intro y
  obtain ⟨x,hx,hz⟩ := h ((latticeCellInputWords c seq k o).symm y)
  refine ⟨latticeCellOutputWords c seq k o x, ?_, ?_⟩
  · simpa only [latticeCellReindex, Matrix.submatrix_apply, Equiv.symm_apply_apply] using hx
  · intro z hne
    exact hz _ (fun he => hne ((latticeCellOutputWords c seq k o).symm_apply_eq.mp he))

theorem latticeCellNode_signed :
    signedSweepColumns (latticeCellReindex c seq k o (latticeCellMatrix c)) :=
  latticeCellReindex_signed c seq k o _ (latticeCellMatrix_signed c)

end
end Q484.Spectral

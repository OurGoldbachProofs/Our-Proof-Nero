import Q484.Tensor.LatticeLocalInputs
import Q484.Spectral.LatticeCellContraction
import Q484.Spectral.Incidence

namespace Q484.Tensor
open Q484.Spectral
open scoped Classical
noncomputable section

variable {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g)

def latticeLocalRead (y : ↥(latticeLocations P)) (f : latticeLocalInputs c y) :
    ∀ o, incidenceBasis (latticeLocation P o)
      (fun s => Fin (R^3) → latticeSiteAlphabet P s) y :=
  fun o s k a =>
    let v := f a.val k (by
      rw [← congrArg Subtype.val s.property]
      exact (cellCheck a.property o).property)
    if h : s.val = c.star a.val then v.2.1
    else v.2.2 ⟨s.val, Finset.mem_erase.mpr ⟨h,a.property⟩⟩

theorem latticeLocalRead_eq (i : latticeFillings (chamberPorts P c))
    (o : Fin r → Fin R) (s : Fin r) :
    latticeLocalRead c (latticeLocation P o s)
      (latticeLocalEquiv c i (latticeLocation P o s)) o ⟨s,rfl⟩ =
        latticeCellPorts c i o s := by
  funext k a
  obtain ⟨a,ha⟩ := a
  by_cases h : s = c.star a
  · subst s
    simp [latticeLocalRead, latticeLocalEquiv, latticeCellPorts, latticeCellEquiv,
      latticeLocation, cellCheck] <;> rfl
  · simp [latticeLocalRead, latticeLocalEquiv, latticeCellPorts, latticeCellEquiv,
      latticeLocation, cellCheck, h] <;> rfl

end
end Q484.Tensor

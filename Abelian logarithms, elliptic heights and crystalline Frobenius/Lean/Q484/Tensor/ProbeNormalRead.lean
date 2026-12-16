import Q484.Tensor.ProbeRescale
import Q484.Spectral.LatticeCellFamily
import Q484.Spectral.FullDiagonal

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical
attribute [local instance] FixedPorts.positive

variable {r R : ℕ} {J : Type} {P : J → FixedPorts r R} {g : Fin r → ℝ}
  {cost : ProbeGlobalCost} {x : Fin r → ℝ × ℝ} {Q : OrdinarySystem (Fin r)} {t : ℝ}

theorem probeCellArray_ne_zero (c : PortChoice P g) (E : CellArray c ℝ)
    (hE : E ≠ 0) : latticeCellArray c E ≠ 0 := by
  intro h
  apply hE
  apply Matrix.ext
  intro u v
  have e := congrFun h ((latticeCellEquiv c).symm (u,v))
  rw [latticeCellArray_entry] at e
  exact Complex.ofReal_eq_zero.mp e

theorem ProbeNormal.cell_read [Fintype J] (normal : ProbeNormal cost x Q t)
    (c : PortChoice P g) (E : CellArray c ℝ) (hE : E ≠ 0) :
    latticeCellCost c Q t E =
      cost (Fin r) x (latticeSiteAlphabet P) (latticeCellArray c E) :=
  (normal.value (latticeSiteAlphabet P) (latticeCellArray c E)
    (probeCellArray_ne_zero c E hE)).symm

theorem ProbeNormal.diagonal_read (normal : ProbeNormal cost x Q t)
    (I : Finset (Fin r)) :
    t * (log (Q.value (fun i => i ∈ I → ZMod 2)
      (fullDiagonal (I : Set (Fin r)) (ZMod 2))) / log 2) =
    cost (Fin r) x (fun i => i ∈ I → ZMod 2)
      (fullDiagonal (I : Set (Fin r)) (ZMod 2)) :=
  (normal.value (fun i => i ∈ I → ZMod 2) _
    (fullDiagonal_ne_zero (I : Set (Fin r)) (ZMod 2))).symm

end Q484.Tensor

import Q484.Spectral.LatticeBoundaryProjection
import Q484.Spectral.LatticeFixedDraw

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R n : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g h : Fin r → ℝ} (c : PortChoice P g) (d : PortChoice P h)
  (seq : Fin n ≃ SweepNode P)
  (w : ∀ i : Fin n, nodeDraw (latticeStop c seq) (fun e => ZMod (P e.1).m) i)
  {L : Type} [Fintype L]
  (s : latticeInputs (chamberPorts P c) → latticeWords (chamberPorts P c) →
    latticeLegs (chamberPorts P c) → L → Bool)

private theorem rawHEq {D D' : J → LatticePorts r R g} (he : D = D')
    (K : Type) [Fintype K] :
    HEq (latticeRawContraction D (L := K)) (latticeRawContraction D' (L := K)) := by
  subst D'
  rfl

def latticeDrawBoundary (b : latticeBoundary P) : ℂ :=
  latticeRawContraction (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
    s ((latticeBoundaryEquiv P c) b).2 ((latticeBoundaryEquiv P c) b).1

theorem latticeDrawBoundary_eq :
    latticeDrawBoundary c seq w s =
      latticeBoundaryValue (latticeFixedDraw c seq w) (latticeDrawChoice c seq w c) s := by
  have he := eq_of_heq (rawHEq (latticeFixedDraw_eq c seq w) L)
  funext b
  exact congrFun (congrFun (congrFun he s) ((latticeBoundaryEquiv P c) b).2)
    ((latticeBoundaryEquiv P c) b).1

theorem latticeDrawProjection :
    Function.Bijective (fun b : {b // latticeDrawBoundary c seq w s b ≠ 0} =>
      ((latticeBoundaryEquiv P d) b.val).2) := by
  rw [latticeDrawBoundary_eq]
  exact latticeBoundaryProjection (latticeFixedDraw c seq w) (latticeDrawChoice c seq w c)
    (latticeDrawChoice c seq w d) s

theorem latticeDrawTernary (b : latticeBoundary P) :
    latticeDrawBoundary c seq w s b = 0 ∨ latticeDrawBoundary c seq w s b = 1 ∨
    latticeDrawBoundary c seq w s b = -1 := by
  rw [latticeDrawBoundary_eq]
  exact latticeRawTernary (latticeFixedDraw c seq w) (latticeDrawChoice c seq w c) s _ _

end
end Q484.Spectral

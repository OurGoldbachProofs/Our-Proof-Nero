import Q484.Spectral.LatticeDrawBoundary
import Q484.Spectral.LatticeLocations

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

private theorem supportPullback {X Y Z : Type} (e : X ≃ Y) (V : Y → ℂ) (f : Y → Z)
    (hf : Function.Bijective (fun y : {y // V y ≠ 0} => f y.val)) :
    Function.Bijective (fun x : {x // V (e x) ≠ 0} => f (e x.val)) := by
  constructor
  · intro x x' h
    exact Subtype.ext (e.injective (congrArg Subtype.val
      (@hf.1 ⟨e x.val,x.property⟩ ⟨e x'.val,x'.property⟩ h)))
  · intro z
    obtain ⟨y,hy⟩ := hf.2 z
    obtain ⟨x,hx⟩ := e.surjective y.val
    refine ⟨⟨x,by rw [hx]; exact y.property⟩,?_⟩
    exact (congrArg f hx).trans hy

variable {r R n : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g h : Fin r → ℝ} (c : PortChoice P g) (d : PortChoice P h)
  (seq : Fin n ≃ SweepNode P)
  (w : ∀ i : Fin n, nodeDraw (latticeStop c seq) (fun e => ZMod (P e.1).m) i)
  {L : Type} [Fintype L]
  (s : latticeInputs (chamberPorts P c) → latticeWords (chamberPorts P c) →
    latticeLegs (chamberPorts P c) → L → Bool)

def latticeLocatedEquiv := (latticeBoundaryEquivLocations P).trans (latticeBoundaryEquiv P c)

theorem latticeLocatedProjection :
    Function.Bijective (fun z : {z //
      latticeDrawBoundary c seq w s (latticeBoundaryEquivLocations P z) ≠ 0} =>
      (latticeLocatedEquiv d z.val).2) :=
  supportPullback (latticeBoundaryEquivLocations P) (latticeDrawBoundary c seq w s)
    (fun b => (latticeBoundaryEquiv P d b).2) (latticeDrawProjection c d seq w s)

end
end Q484.Spectral


import Q484.Spectral.LatticeLocatedProjection
import Q484.Spectral.Incidence
import Q484.Spectral.SweepGridMatrix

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
  {S : Type} (snap : ↥(latticeLocations P) → S)

def latticeMeshEquiv :=
  (incidenceEquiv snap (latticeBoundaryAlphabet P)).symm.trans (latticeLocatedEquiv c)

theorem latticeMeshReindex (V : latticeOutputs (chamberPorts P c) →
    latticeInputs (chamberPorts P c) → ℂ) :
    gridReindex (latticeMeshEquiv c snap) V =
      incidenceTensor snap (latticeBoundaryAlphabet P) (gridReindex (latticeLocatedEquiv c) V) :=
  rfl

def latticeMeshExact :=
  incidenceTensor snap (latticeBoundaryAlphabet P)
    (fun z => latticeDrawBoundary c seq w s (latticeBoundaryEquivLocations P z))

theorem latticeMeshProjection :
    Function.Bijective (fun z : {z // latticeMeshExact c seq w s snap z ≠ 0} =>
      (latticeMeshEquiv d snap z.val).2) := by
  let u := incidenceEquiv snap (latticeBoundaryAlphabet P)
  let V := fun z => latticeDrawBoundary c seq w s (latticeBoundaryEquivLocations P z)
  let f : {z // V z ≠ 0} → latticeInputs (chamberPorts P d) :=
    fun z => (latticeLocatedEquiv d z.val).2
  have hf : Function.Bijective f := latticeLocatedProjection c d seq w s
  constructor
  · intro x y hxy
    have he : (⟨u.symm x.val,x.property⟩ : {z // V z ≠ 0}) = ⟨u.symm y.val,y.property⟩ :=
      hf.1 hxy
    exact Subtype.ext (u.symm.injective (congrArg Subtype.val he))
  · intro y
    obtain ⟨x,hx⟩ := hf.2 y
    refine ⟨⟨u x.val,?_⟩,?_⟩
    · change V (u.symm (u x.val)) ≠ 0
      rw [u.symm_apply_apply]
      exact x.property
    · change (latticeLocatedEquiv d (u.symm (u x.val))).2 = y
      rw [u.symm_apply_apply]
      exact hx

end
end Q484.Spectral

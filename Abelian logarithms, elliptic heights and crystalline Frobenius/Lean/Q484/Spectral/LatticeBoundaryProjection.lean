import Q484.Spectral.LatticeBoundaryEquiv

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

private theorem projectionGraph {B X Y : Type} (e : B ≃ X × Y) (p : B → Prop)
    (h : ∀ y, ∃ x, ∀ b, (e b).2 = y → (p b ↔ x = (e b).1)) :
    Function.Bijective (fun b : Subtype p => (e b.val).2) := by
  constructor
  · intro b b' he
    obtain ⟨x,hx⟩ := h (e b.val).2
    exact Subtype.ext (e.injective (Prod.ext (((hx b.val rfl).mp b.property).symm.trans
      ((hx b'.val he.symm).mp b'.property)) he))
  · intro y
    obtain ⟨x,hx⟩ := h y
    have hy := e.apply_symm_apply (x,y)
    have h₂ : (e (e.symm (x,y))).2 = y := congrArg Prod.snd hy
    exact ⟨⟨e.symm (x,y),(hx _ h₂).mpr (congrArg Prod.fst hy).symm⟩,h₂⟩

variable {r R : ℕ} {J : Type} [Fintype J] (P : J → FixedPorts r R)
  {g h : Fin r → ℝ} (c : PortChoice P g) (d : PortChoice P h)
  {L : Type} [Fintype L]
  (s : latticeInputs (chamberPorts P c) → latticeWords (chamberPorts P c) →
    latticeLegs (chamberPorts P c) → L → Bool)

def latticeBoundaryValue (b : latticeBoundary P) : ℂ :=
  latticeRawContraction (chamberPorts P c) s ((latticeBoundaryEquiv P c) b).2
    ((latticeBoundaryEquiv P c) b).1

theorem latticeBoundaryProjection :
    Function.Bijective (fun b : {b // latticeBoundaryValue P c s b ≠ 0} =>
      ((latticeBoundaryEquiv P d) b.val).2) := by
  apply projectionGraph (latticeBoundaryEquiv P d) (fun b => latticeBoundaryValue P c s b ≠ 0)
  intro y
  obtain ⟨w,hw,_⟩ := latticeWords_unique (chamberPorts P d) y
  refine ⟨latticeOutput (chamberPorts P d) y w, fun b hb => ?_⟩
  let t : latticeInputs (chamberPorts P d) → latticeWords (chamberPorts P d) →
      latticeLegs (chamberPorts P d) → Unit → Bool := fun _ _ _ _ => false
  refine (latticeActualSupport_change P c d (boundarySymbols P b) s t).trans ?_
  change latticeRawContraction (chamberPorts P d) t ((latticeBoundaryEquiv P d) b).2
    ((latticeBoundaryEquiv P d) b).1 ≠ 0 ↔ _
  rw [hb,latticeRawContraction_eq,latticeContraction_eq]
  exact sweepCoefficient_ne_zero _ _ _ (latticeWords_unique (chamberPorts P d)) y w hw _

end
end Q484.Spectral

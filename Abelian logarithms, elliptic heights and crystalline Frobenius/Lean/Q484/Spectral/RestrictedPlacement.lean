import Q484.Spectral.StationStep

namespace Q484.Spectral
open scoped Classical

variable {Δ : Set (ℝ × ℝ) → ℝ}

/-- ATG 1.1 support extension in ordinary coordinates. Legs at a common
site are grouped before extension. Both placements have positive scale.
Quantifying the finite enumeration lets the caller use its own range instance. -/
def WholePlane.supportLaw (G : WholePlane Δ) : Prop :=
  ∀ (S I : Type) [Fintype S] [Fintype I] (p : I → S) [Fintype ↥(Set.range p)]
    (q : S → ℝ × ℝ) (hq : Function.Injective q) (aq : 0 < Δ (Set.range q))
    (ap : 0 < Δ (Set.range (fun x : ↥(Set.range p) => q x.val)))
    (D : I → Type) [∀ i, Fintype (D i)] (T : (∀ i, D i) → ℂ),
    (G.atSites S q hq aq).placed p D T =
      (G.atSites ↥(Set.range p) (fun x => q x.val)
        (hq.comp Subtype.val_injective) ap).placed (fun i => ⟨p i, i, rfl⟩) D T ^
        (Δ (Set.range (fun x : ↥(Set.range p) => q x.val)) / Δ (Set.range q))

theorem StationFamily.localExtension_of_supportLaw {s : ℕ} {U : ℝ} {Γ : Type*}
    (F : StationFamily s U Γ) (law : ∀ γ, (F.system γ).supportLaw) :
    F.localExtension := by
  intro γ j h D inst T
  have e := @law γ (ExtendedSites s) (Bool × Bool) _ _ (stepSite j)
    (localSitesFinite j) (extendedPosition s U) (extendedPosition_injective F.hs F.hu F.hsU)
    F.extended_pos h D inst T
  rw [projectedScale F.hs F.hu F.hsU F.hull] at e
  exact e

end Q484.Spectral

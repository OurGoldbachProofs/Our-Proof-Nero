import Q484.Spectral.StationFamily
import Q484.Spectral.StepGeometry
import Q484.Spectral.SystemIncidence

namespace Q484.Spectral
open scoped Classical
noncomputable section
variable {s : ℕ} {U : ℝ} {Γ : Type*}

abbrev localSites (j : Fin s) := ↥(Set.range (stepSite j))

instance localSitesFinite (j : Fin s) : Fintype (localSites j) :=
  Fintype.ofFinite _

def localLeg (j : Fin s) (i : Bool × Bool) : localSites j := ⟨stepSite j i, i, rfl⟩

theorem localLeg_surj (j : Fin s) : Function.Surjective (localLeg j) := by
  rintro ⟨x, i, rfl⟩
  exact ⟨i, rfl⟩

def localPosition (j : Fin s) (U : ℝ) (i : localSites j) := extendedPosition s U i.val

theorem localPosition_range (j : Fin s) (U : ℝ) :
    Set.range (localPosition j U) = Set.range (extendedPosition s U ∘ stepSite j) := by
  ext x
  constructor
  · rintro ⟨⟨_, i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨localLeg j i, rfl⟩

namespace StationFamily
variable (F : StationFamily s U Γ)

def localScale (j : Fin s) := F.Δ (Set.range (localPosition j U))

theorem localBounds (j : Fin s)
    (lower : ∀ p q r v, cartesianLength q r ≤ F.Δ {p,q,r,v})
    (tree : ∀ p q r v, F.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v) :
    0 < F.localScale j ∧ F.localScale j ≤
      2 * stationLength (stationAbscissa s U) (U^20)⁻¹ s j.rev.val := by
  unfold localScale
  rw [localPosition_range]
  exact stepSiteScale j F.Δ lower tree (le_trans (by norm_num) F.hu) F.hsU

def atStep (γ : Γ) (j : Fin s) (h : 0 < F.localScale j) : OrdinarySystem (localSites j) :=
  (F.system γ).atSites _ (localPosition j U)
    ((extendedPosition_injective F.hs F.hu F.hsU).comp Subtype.val_injective) h

end StationFamily
end
end Q484.Spectral

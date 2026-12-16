import Q484.Spectral.FlatPlane
import Q484.Spectral.SubsetDiagonal
import Q484.Spectral.RestrictedPlacement
import Q484.Spectral.LogScalePower
import Q484.Spectral.PlacedPositive

namespace Q484.Spectral.FlatCost
open Q484.Tensor Real
open scoped Classical
noncomputable section
variable {δ : Set (ℝ × ℝ) → ℝ} (F : FlatCost (finiteHullExtension δ))

theorem diagonals : F.plane.diagonals := by
  intro S _ _ x hx ap I hI D _ _
  letI : Nonempty ↥I := hI.to_subtype
  have h := F.globalDiagonal (fun i : ↥I => x i.val) (hx.comp Subtype.val_injective) D
  have er : Set.range (fun i : ↥I => x i.val) = x '' I := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  rw [er] at h
  rw [subsetDiagonal, ← (F.atNormal x hx ap).placed _ _ _ (fullDiagonal_ne_zero _ _)]
  exact h

theorem support : F.plane.supportLaw := by
  intro S I _ _ p _ q hq aq ap D _ V
  let e : I → ↥(Set.range p) := fun i => ⟨p i,i,rfl⟩
  let x := fun i : ↥(Set.range p) => q i.val
  have hx : Function.Injective x := hq.comp Subtype.val_injective
  let G := F.plane.atSites S q hq aq
  let H := F.plane.atSites _ x hx ap
  change G.placed p D V = H.placed e D V ^
    (finiteHullExtension δ (Set.range x) / finiteHullExtension δ (Set.range q))
  by_cases hv : V = 0
  · rw [G.placedZero p D V hv,H.placedZero e D V hv]
    exact logScalePower_zero aq ap
  · exact logScalePower (G.placedPositive p D V hv) (H.placedPositive e D V hv) aq ap
      (((F.atNormal q hq aq).placed p D V hv).symm.trans
        ((F.atNormal x hx ap).placed e D V hv))

end
end Q484.Spectral.FlatCost

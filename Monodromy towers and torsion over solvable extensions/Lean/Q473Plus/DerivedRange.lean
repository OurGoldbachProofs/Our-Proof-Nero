import Q473Plus.WordBaseChange
import Q473Plus.WordCongruence
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

theorem derived_range_image {G H : Type*} [Group G] [Group H] (ρ : G →* H)
    (U : Subgroup H) (eq : ρ.range = U) (h : ℕ) :
    ρ '' (Subgroup.derivedSeries G h : Set G) =
      U.subtype '' (Subgroup.derivedSeries U h : Set U) := by
  subst U
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨ρ.rangeRestrict x,Subgroup.map_derivedSeries_le_derivedSeries ρ.rangeRestrict h
      ⟨x,hx,rfl⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨g,hg,e⟩ := Subgroup.derivedSeries_le_map_derivedSeries ρ.rangeRestrict_surjective h hx
    exact ⟨g,hg,congrArg Subtype.val e⟩

theorem derived_range_project {G H T : Type*} [Group G] [Group H] (ρ : G →* H)
    (U : Subgroup H) (eq : ρ.range = U) (h : ℕ) (π : H → T) :
    (fun σ => π (ρ σ)) '' (Subgroup.derivedSeries G h : Set G) =
      (fun u : U => π u.val) '' (Subgroup.derivedSeries U h : Set U) := by
  change (π ∘ ρ) '' _ = (π ∘ U.subtype) '' _
  simpa only [Set.image_image, Function.comp_def] using congrArg (Set.image π) (derived_range_image ρ U eq h)

end Q473Plus


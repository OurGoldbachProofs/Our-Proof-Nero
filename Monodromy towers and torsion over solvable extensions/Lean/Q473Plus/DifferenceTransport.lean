import Q473Plus.DifferenceMap

namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge Matrix Exact

variable {p : ℕ} [Fact p.Prime] {I X G V : Type*} [AddCommGroup X] [AddCommGroup V]
    [Fintype I] [DecidableEq I] [Group G] [DistribMulAction G X]

def actionDifferences (A : G → V → V) (h : ℕ) (L : AddSubgroup V) :=
  AddSubgroup.closure {v | ∃ g ∈ Subgroup.derivedSeries G h, ∃ x ∈ L, A g x - x = v}

theorem difference_transport (E : LayerCoordinates p I X) (f : (I → ℤ_[p]) →+ V)
    (A : G → V → V)
    (act : ∀ g v, f ((LayerCoordinates.representation G E g).val.transpose.mulVec v) = A g (f v))
    (h : ℕ) :
    (integralCoinvariants (LayerCoordinates.representation G E).range h).toAddSubgroup.map f =
      actionDifferences A h f.range := by
  let ρ := LayerCoordinates.representation G E
  rw [integralCoinvariants,difference_map,actionDifferences]
  congr 1
  ext z
  constructor
  · rintro ⟨i,x,rfl⟩
    obtain ⟨g,hg,he⟩ := Subgroup.derivedSeries_le_map_derivedSeries ρ.rangeRestrict_surjective h i.property
    refine ⟨g,hg,f x,⟨x,rfl⟩,?_⟩
    rw [map_sub,← act]
    change f ((ρ g).val.transpose.mulVec x) - f x = f (i.val.val.val.transpose.mulVec x) - f x
    rw [show ρ g = i.val.val from congrArg Subtype.val he]
  · rintro ⟨g,hg,_,⟨x,rfl⟩,rfl⟩
    have hi := Subgroup.map_derivedSeries_le_derivedSeries ρ.rangeRestrict h
      (show ρ.rangeRestrict g ∈ (Subgroup.derivedSeries G h).map ρ.rangeRestrict from ⟨g,hg,rfl⟩)
    refine ⟨⟨_,hi⟩,x,?_⟩
    rw [map_sub,← act]
    rfl

end Q473Plus

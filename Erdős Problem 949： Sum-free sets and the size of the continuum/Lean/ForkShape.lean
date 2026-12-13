import ForkShapeBase
import OriginalShapeBase
import DangerCentre
import HistorySeed

namespace E949.History
open E949.Ranked E949.Restriction.Padding
open scoped Classical
noncomputable section

variable {α : Type} [LinearOrder α] [OrderBot α] {I X : Frame α}
    {src : X.coord → I.coord} {side : I.coord → Option Bool}
    {x y p : I.coord → ℚ} {w : X.coord → ℚ} {ξ ζ η : I.coord}


theorem Fork.shape
    {A B : Set (I.coord → ℚ)}
    (fork : Fork I X src side w)
    (seed : Seed I.ht I.pair I.closure side x y ξ ζ)
    (g : InitialGeometry I.ht I.pair side A B x y ξ η)
    (spec : I.spectrum = initialSpectrum A B x y side)
    (good : Good (⟨I,Set.univ⟩ : State α))
    (cross : ∀ i, side i = some false → ∀ j, side j = some true →
      ∀ r, side r = none → I.ht r ≤ rank I.ht I.pair {i,j}) :
    Shape X src side ξ x y w := by
  obtain ⟨e,f,p,j,U,danger,mixed,split,fix,same,bound,sign⟩ := fork
  obtain ⟨sj,used,_,⟨a,ha,left⟩,⟨b,hb,right⟩,_⟩ :=
    g.mixed_centre spec good cross danger mixed
  have data : ∃ s, ForkSum e f p w s := by
    rcases sign with eq|eq
    · exact ⟨1,one_ne_zero,fun i => by rw [eq,Pi.add_apply,one_mul],same,bound⟩
    · exact ⟨-1,neg_ne_zero.mpr one_ne_zero,
        fun i => by rw [eq,Pi.neg_apply,Pi.add_apply,neg_one_mul],same,bound⟩
  obtain ⟨s,d⟩ := data
  have pξ : p ξ ≠ 0 := by
    rw [left _ seed.left]
    exact mul_ne_zero ha seed.useLeft
  have pζ : p ζ ≠ 0 := by
    rw [right _ seed.right]
    exact mul_ne_zero hb seed.useRight
  have pη : p η ≠ 0 := by
    rw [right _ g.right]
    exact mul_ne_zero hb g.useRight
  have fixed : e.f ξ = f.f ξ := fix ξ (ht_le_rank I.ht I.pair used)
  constructor
  · refine ⟨e.f η,by rw [e.origin,g.right],d.used pη,d.height_le ?_⟩
    intro i hi
    apply (e.branch.order i (Set.mem_univ _) η (Set.mem_univ _)).mp
    by_cases h : side i = some true
    · apply g.top
      intro z
      exact hi (by rw [right _ h,z,mul_zero])
    · exact g.high _ h
  · refine ⟨e.f ξ,e.origin ξ,by rw [e.origin,seed.left],d.used pξ,?_⟩
    intro k sk wk
    rcases (d.origin_of_used wk).1 with h|h
    · apply d.height_le
      intro i _
      have he := e.transfer_pair (seed.pair _ sk i)
      rwa [← h] at he
    · apply d.swap.height_le
      intro i _
      have he := f.transfer_pair (seed.pair _ sk i)
      rwa [← fixed,← h] at he
  · intro i si wi
    have xiζ : ξ ≠ ζ := by
      intro h
      have hs := seed.left
      rw [h,seed.right] at hs
      contradiction
    refine ⟨e.f ξ,e.f ζ,by rw [e.origin,seed.left],by rw [e.origin,seed.right],
      d.used pξ,d.used pζ,?_⟩
    have sameRoot := fix (src i) (seed.reserved _ used _ si).le
    have image : i = e.f (src i) :=
      (d.origin_of_used wi).1.elim id (fun h => h.trans sameRoot.symm)
    have he := e.transfer_closure xiζ (seed.coverage _ si)
    rwa [← image] at he
  · refine ⟨s*b,mul_ne_zero d.nonzero hb,d.amplitudes right,?_⟩
    intro unsplit
    exact (unsplit _ _ (d.split sj danger.1 split).1).elim

#print axioms Fork.shape
end
end E949.History


import PairBoth
import PairWeak
import PairShape

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α σ : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}
    {src : X.coord → σ} {side : σ → Option Bool} {ξ : σ} {x y : σ → ℚ}
    {p w z : Y.coord → ℚ} {t : X.coord → ℚ} {j : Y.coord} {u : X.coord}

theorem lifted_on_side (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    {U : Set (Y.coord → ℚ)}
    (lifted : LiftedDanger X Y l left p j U ∨ LiftedDanger X Y r right p j U) :
    ∃ b, OnSide D.side p b := by
  rcases lifted with ⟨_,_,carry,_⟩ | ⟨_,_,carry,_⟩
  · refine ⟨false,?_⟩
    intro i hi
    have mem : i ∈ Set.range l := by
      by_contra hn
      exact hi ((congrFun carry i).symm.trans (hl.2 _ _ hn))
    obtain ⟨a,rfl⟩ := mem
    exact D.ls a
  · refine ⟨true,?_⟩
    intro i hi
    have mem : i ∈ Set.range r := by
      by_contra hn
      exact hi ((congrFun carry i).symm.trans (hr.2 _ _ hn))
    obtain ⟨a,rfl⟩ := mem
    exact D.rs a

/-- Transport the mixed-centre P exclusion through a type II step. The
lift forces the centre onto one branch. Fresh endpoints are then ruled
out, and the surviving equation descends to the previous spectrum. -/
theorem mixedP_strong (D : Twin l r) {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True level)
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    (safe : MixedPSafe X src side ξ y)
    (profiles : ∀ p j U, Danger X p j U → Mixed (side ∘ src) p → PairProfile X src side ξ y p j)
    (lift : ∀ p j U, Danger Y p j U → Mixed (side ∘ src ∘ D.fold) p →
      LiftedDanger X Y l left p j U ∨ LiftedDanger X Y r right p j U)
    (ne : l u ≠ r u) (nz : t u ≠ 0)
    (tc : Mixed (side ∘ src) t → Centre X src side ξ y t u)
    (shapes : ∀ v ∈ X.spectrum, Mixed (side ∘ src) v → Shape X src side ξ x y v)
    (spec : Y.spectrum = (left '' X.spectrum ∪ right '' X.spectrum) ∪
       {left t + right t, -(left t + right t)}) :
    MixedPSafe Y (src ∘ D.fold) side ξ y := by
  intro p j U danger profile neg pj w hw z hz eq wj zj
  have lifted := lift p j U danger profile.mixed
  have ps := lifted_on_side D hl hr lifted
  obtain ⟨L,R,_,ls,_,rs⟩ := copy_embeddings D hl hr bl br (Or.inr ⟨t,u,ne,nz,spec⟩)
  obtain ⟨wo,zo⟩ := pair_endpoints_old D T hl hr profile.centre profile.cover ne nz tc
    (fun _ hv hm => shape_old_branch shapes L R ls rs hv hm) ps spec neg hw hz eq pj zj
  have old : left '' X.spectrum ∪ right '' X.spectrum ⊆ Y.spectrum := by
    rw [spec]
    exact Set.subset_union_left
  exact mixedP_old D hl hr bl br safe profiles old profile lifted neg pj wo zo eq wj zj

#print axioms lifted_on_side
#print axioms mixedP_strong
end E949.History

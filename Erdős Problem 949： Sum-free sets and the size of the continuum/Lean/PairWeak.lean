import PairProfile
import HistoryEmbedding

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical
noncomputable section
variable {α σ : Type} [LinearOrder α] [OrderBot α]
    {X Y : Frame α} {src : X.coord → σ} {side : σ → Option Bool}
    {ξ : σ} {y : σ → ℚ}
    {l r : X.coord → Y.coord} {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

/-- Sum the two entries over a private fibre and count a root entry once. -/
def foldPair {ι κ : Type} (l r : ι → κ) : (κ → ℚ) →+ (ι → ℚ) where
  toFun w i := if l i = r i then w (l i) else w (l i) + w (r i)
  map_zero' := by funext i; simp
  map_add' := by
    intro w z
    funext i
    by_cases h : l i = r i <;> simp only [Pi.add_apply,h,ite_true,ite_false] <;> abel

theorem foldPair_left (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    (u : X.coord → ℚ) : foldPair l r (left u) = u := by
  funext i
  change (if l i = r i then left u (l i) else left u (l i)+left u (r i)) = u i
  by_cases h : l i = r i
  · rw [if_pos h,hl.1]
  · have hv := (twin_values D hl hr u i h).2
    rw [Pi.add_apply,hr.1] at hv
    rw [if_neg h,hl.1]
    linarith

theorem foldPair_right (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    (u : X.coord → ℚ) : foldPair l r (right u) = u := by
  funext i
  change (if l i = r i then right u (l i) else right u (l i)+right u (r i)) = u i
  by_cases h : l i = r i
  · rw [if_pos h,h,hr.1]
  · have hv := (twin_values D hl hr u i h).1
    rw [Pi.add_apply,hl.1] at hv
    rw [if_neg h,hr.1]
    linarith

theorem mixedP_old (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    (_bl : Branch X Y Set.univ l) (_br : Branch X Y Set.univ r)
    (safe : MixedPSafe X src side ξ y)
    (profiles : ∀ p j U, Danger X p j U → Mixed (side ∘ src) p → PairProfile X src side ξ y p j)
    (old : left '' X.spectrum ∪ right '' X.spectrum ⊆ Y.spectrum)
    {p : Y.coord → ℚ} {j : Y.coord} {w z : Y.coord → ℚ}
    (profile : PairProfile Y (src ∘ D.fold) side ξ y p j)
    {U : Set (Y.coord → ℚ)}
    (lifted : LiftedDanger X Y l left p j U ∨ LiftedDanger X Y r right p j U)
    (neg : p ∉ Y.spectrum) (pj : p j ≠ 0)
    (hw : w ∈ left '' X.spectrum ∪ right '' X.spectrum)
    (hz : z ∈ left '' X.spectrum ∪ right '' X.spectrum)
    (eq : w+z=p+p) (wj : w j=p j) (zj : z j=p j) : False := by
  let F := foldPair l r
  have L : ∀ u, F (left u) = u := foldPair_left (X := X) (Y := Y) D hl hr
  have R : ∀ u, F (right u) = u := foldPair_right (X := X) (Y := Y) D hl hr
  have val : ∀ v, (∃ u, v = left u ∨ v = right u) →
      ∀ a, v a ≠ 0 → F v (D.fold a) = v a := by
    rintro _ ⟨u,rfl|rfl⟩ a he
    · have mem : a ∈ Set.range l := by by_contra h; exact he (hl.2 _ _ h)
      obtain ⟨b,rfl⟩ := mem
      rw [D.left,L,hl.1]
    · have mem : a ∈ Set.range r := by by_contra h; exact he (hr.2 _ _ h)
      obtain ⟨b,rfl⟩ := mem
      rw [D.right,R,hr.1]
  have lp : ∃ u, p = left u ∨ p = right u := by
    rcases lifted with ⟨_,_,e,_⟩|⟨_,_,e,_⟩
    · exact ⟨_,Or.inl e.symm⟩
    · exact ⟨_,Or.inr e.symm⟩
  have danger : ∃ V, Danger X (F p) (D.fold j) V := by
    rcases lifted with ⟨i,e,ep,_,h⟩|⟨i,e,ep,_,h⟩
    · have f : F p = pull l p := (congrArg F ep).symm.trans (L _)
      rw [f,← e,D.left]
      exact ⟨_,h⟩
    · have f : F p = pull r p := (congrArg F ep).symm.trans (R _)
      rw [f,← e,D.right]
      exact ⟨_,h⟩
  have oldfold : ∀ t ∈ left '' X.spectrum ∪ right '' X.spectrum,
      F t ∈ X.spectrum ∧ (∃ u, t = left u ∨ t = right u) := by
    rintro _ (⟨u,h,rfl⟩|⟨u,h,rfl⟩)
    · exact ⟨by rwa [L],⟨u,Or.inl rfl⟩⟩
    · exact ⟨by rwa [R],⟨u,Or.inr rfl⟩⟩
  have transfer : ∀ b : Bool, (∃ i, (side ∘ (src ∘ D.fold)) i = some b ∧ p i ≠ 0) →
      ∃ i, (side ∘ src) i = some b ∧ F p i ≠ 0 := by
    rintro b ⟨i,hi,ne⟩
    exact ⟨D.fold i,hi,by rwa [val _ lp _ ne]⟩
  have mixed : Mixed (side ∘ src) (F p) :=
    ⟨transfer _ profile.mixed.1,transfer _ profile.mixed.2⟩
  obtain ⟨V,d⟩ := danger
  obtain ⟨aw,lw⟩ := oldfold w hw
  obtain ⟨az,lz⟩ := oldfold z hz
  refine safe _ _ _ d (profiles _ _ _ d mixed) d.2.2.2.2.2.1 d.1 _ aw _ az ?_ ?_ ?_
  · rw [← map_add,← map_add,eq]
  · rw [val _ lw j (by rwa [wj]),val _ lp j pj,wj]
  · rw [val _ lz j (by rwa [zj]),val _ lp j pj,zj]

theorem mixedP_weak (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    (safe : MixedPSafe X src side ξ y)
    (profiles : ∀ p j U, Danger X p j U → Mixed (side ∘ src) p → PairProfile X src side ξ y p j)
    (lift : ∀ p j U, Danger Y p j U → Mixed (side ∘ (src ∘ D.fold)) p →
      LiftedDanger X Y l left p j U ∨ LiftedDanger X Y r right p j U)
    (spec : Y.spectrum = left '' X.spectrum ∪ right '' X.spectrum) :
    MixedPSafe Y (src ∘ D.fold) side ξ y := by
  intro p j U d profile neg pj w hw z hz eq wj zj
  rw [spec] at hw hz
  exact mixedP_old D hl hr bl br safe profiles (by rw [spec]) profile
    (lift p j U d profile.mixed) neg pj hw hz eq wj zj

#print axioms mixedP_old
#print axioms mixedP_weak
end
end E949.History


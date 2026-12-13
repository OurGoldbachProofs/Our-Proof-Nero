import HistoryControl
namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
variable {α σ : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
  {src : X.coord → σ} {side : σ → Option Bool} {xi : σ}
  {l r : X.coord → Y.coord} {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

theorem old_control (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    {w : Y.coord → ℚ} (mem : w ∈ left '' X.spectrum ∪ right '' X.spectrum)
    (m : Mixed (side ∘ (src ∘ D.fold)) w) {i k}
    (h : SplitAt Y (src ∘ D.fold) side w i k) :
    together (D.side i) (D.side k) ∧ Inherited X Y D.fold src side w i k := by
  have aux : ∀ (f : X.coord → Y.coord) (send : (X.coord → ℚ) → (Y.coord → ℚ))
      (b : Bool), Relabels f send → (∀ a, D.fold (f a) = a) →
      (∀ a, together (D.side (f a)) (some b)) → w ∈ send '' X.spectrum →
      together (D.side i) (D.side k) ∧ Inherited X Y D.fold src side w i k := by
    rintro f send b rel fold pet ⟨x,hx,e⟩
    have key : ∀ a, w a ≠ 0 → together (D.side a) (some b) ∧ w a = x (D.fold a) := by
      intro a ha
      have mem' : a ∈ Set.range f := by
        by_contra bad
        exact ha (e ▸ rel.2 x a bad)
      obtain ⟨j,rfl⟩ := mem'
      exact ⟨pet j,by rw [← e,rel.1,fold]⟩
    obtain ⟨ne,eq,bside,wi,wk⟩ := h
    obtain ⟨ai,ei⟩ := key i wi
    obtain ⟨ak,ek⟩ := key k wk
    have pair : together (D.side i) (D.side k) := by
      by_contra hn
      cases shared_branch _ _ _ ai ak hn
    refine ⟨pair,x,hx,?_,⟨fun he => ne (D.injective _ _ pair he),eq,bside,
      fun he => wi (ei.trans he),fun he => wk (ek.trans he)⟩,fun j hj => (key j hj).2⟩
    exact (mixed_relabel rel fold (side ∘ src) x).mp (by rwa [e])
  exact mem.elim (aux l left false hl D.left D.ls) (aux r right true hr D.right D.rs)

theorem fresh_control (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    {p : X.coord → ℚ} (unique : Mixed (side ∘ src) p → Unsplit X src side p)
    {w : Y.coord → ℚ} (sign : w = left p + right p ∨ w = -(left p + right p))
    (m : Mixed (side ∘ (src ∘ D.fold)) w) {i k}
    (h : SplitAt Y (src ∘ D.fold) side w i k) :
    Mixed (side ∘ src) p ∧ ¬ together (D.side i) (D.side k) := by
  have mp : Mixed (side ∘ src) p := by
    apply (mixed_fork D hl hr (side ∘ src) p).mp
    rcases sign with he|he
    · rwa [← he]
    · exact (mixed_opposite _ _).mp (by rwa [← he])
  refine ⟨mp,?_⟩
  intro pair
  have nz : ∀ a, w a ≠ 0 → p (D.fold a) ≠ 0 := by
    intro a ha bad
    have z : left p a = 0 := by
      by_cases mem : a ∈ Set.range l
      · obtain ⟨j,rfl⟩ := mem
        rw [D.left] at bad
        rwa [hl.1]
      · exact hl.2 p a mem
    have z' : right p a = 0 := by
      by_cases mem : a ∈ Set.range r
      · obtain ⟨j,rfl⟩ := mem
        rw [D.right] at bad
        rwa [hr.1]
      · exact hr.2 p a mem
    apply ha
    rcases sign with he|he <;> simp [he,z,z']
  exact unique mp _ _ ⟨fun e => h.1 (D.injective _ _ pair e),h.2.1,h.2.2.1,
    nz _ h.2.2.2.1,nz _ h.2.2.2.2⟩

variable (c : Control X src side xi) (D : Twin l r)
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
include c D hl hr bl br

theorem control_I (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure False ⊥)
    (spec : Y.spectrum = left '' X.spectrum ∪ right '' X.spectrum) :
    Control Y (src ∘ D.fold) side xi := by
  refine c.update D hl hr bl br T ?_ 0 ?_
  · intro _ _ w hw
    change w ∈ Y.spectrum ∩ {u | ¬ Mixed ((side ∘ src) ∘ D.fold) u} at hw
    rw [spec] at hw
    rw [pure_old D hl hr (side ∘ src) X.spectrum] at hw
    exact Or.imp_right Or.inl hw
  · intro w hw m i k h
    rw [spec] at hw
    exact Or.inl (old_control D hl hr hw m h)

theorem control_II {level : α} {p : X.coord → ℚ} {j U}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True level)
    (spec : Y.spectrum = (left '' X.spectrum ∪ right '' X.spectrum) ∪
      {left p + right p, -(left p + right p)})
    (g : Good (full (pureFrame X (side ∘ src)))) (ret : PureReturn X (side ∘ src))
    (d : Danger X p j U) (unique : Mixed (side ∘ src) p → Unsplit X src side p) :
    Control Y (src ∘ D.fold) side xi := by
  have old : ∀ w ∈ Y.spectrum, Mixed (side ∘ (src ∘ D.fold)) w → ∀ i k,
      SplitAt Y (src ∘ D.fold) side w i k →
      (together (D.side i) (D.side k) ∧ Inherited X Y D.fold src side w i k) ∨
      (Mixed (side ∘ src) p ∧ ¬ together (D.side i) (D.side k) ∧
        (w = left p + right p ∨ w = -(left p + right p))) := by
    intro w hw m i k h
    rw [spec] at hw
    rcases hw with o|s
    · exact Or.inl (old_control D hl hr o m h)
    · have u := fresh_control D hl hr unique s m h
      exact Or.inr ⟨u.1,u.2,s⟩
  by_cases mp : Mixed (side ∘ src) p
  · refine c.update D hl hr bl br (weak_table (X := X) (Y := Y) T) ?_
      (left p + right p) ?_
    · intro _ _ w hw
      change w ∈ Y.spectrum ∩ {u | ¬ Mixed ((side ∘ src) ∘ D.fold) u} at hw
      rw [spec,Set.union_inter_distrib_right,pure_old D hl hr,pure_fork D hl hr] at hw
      rcases hw with o|n
      · exact Or.imp_right Or.inl o
      · exact (n.2 mp).elim
    · intro w hw m i k h
      exact Or.imp_right (fun s => ⟨id,s.2⟩) (old w hw m i k h)
  · refine c.update D hl hr bl br T ?_ (left p + right p) ?_
    · intro e v w hw
      change w ∈ Y.spectrum ∩ {u | ¬ Mixed ((side ∘ src) ∘ D.fold) u} at hw
      rw [spec,Set.union_inter_distrib_right,pure_old D hl hr,pure_fork D hl hr] at hw
      rcases hw with o|n
      · exact Or.imp_right Or.inl o
      · obtain ⟨_,dv,_⟩ := ret p j U d mp
        exact Or.inr (Or.inr ⟨p,⟨trivial,v.danger g dv⟩,n.1⟩)
    · intro w hw m i k h
      exact Or.inl ((old w hw m i k h).resolve_right fun n => mp n.1)

#print axioms control_I
#print axioms control_II
end E949.History

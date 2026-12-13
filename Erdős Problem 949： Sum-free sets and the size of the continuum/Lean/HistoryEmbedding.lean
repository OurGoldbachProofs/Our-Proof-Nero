import HistoryNew
import HistoryCompose

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α]

/-- A labelled copy of I inside X. The spectrum restricted to the image is
    precisely the old spectrum, even if later steps introduce new positives. -/
structure Embedding (I X : Frame α) (src : X.coord → I.coord) where
  f : I.coord → X.coord
  send : (I.coord → ℚ) → (X.coord → ℚ)
  labels : Relabels f send
  branch : Branch I X Set.univ f
  origin : ∀ i, src (f i) = i
  exactSpec : ∀ p, send p ∈ X.spectrum ↔ p ∈ I.spectrum

variable {I X Y : Frame α} {src : X.coord → I.coord} {fold : Y.coord → X.coord}

namespace Embedding

def ident (I : Frame α) : Embedding I I id where
  f := id
  send := id
  labels := ⟨fun _ _ => rfl, fun _ i h => False.elim (h ⟨i,rfl⟩)⟩
  branch := {
    order := fun _ _ _ _ => Iff.rfl
    comparison := by
      intro i _ D _
      simp only [Finset.image_id,id_eq]
    closure := fun _ _ _ _ _ _ _ => Iff.rfl }
  origin := fun _ => rfl
  exactSpec := fun _ => Iff.rfl

theorem inj (e : Embedding I X src) : Function.Injective e.f :=
  Function.LeftInverse.injective e.origin

def comp (e : Embedding I X src) (g : Embedding X Y fold) :
    Embedding I Y (src ∘ fold) where
  f := g.f ∘ e.f
  send := g.send ∘ e.send
  labels := e.labels.compose g.labels
  branch := e.branch.compose g.branch e.inj (fun _ _ => Set.mem_univ _)
  origin i := by simp only [Function.comp_apply,g.origin,e.origin]
  exactSpec p := (g.exactSpec (e.send p)).trans (e.exactSpec p)

theorem comp_danger (e : Embedding I X src) (g : Embedding X Y fold)
    {p j U} (h : LiftedDanger X Y g.f g.send p j U)
    (h' : LiftedDanger I X e.f e.send (pull g.f p) (fold j) (pull g.f '' U)) :
    LiftedDanger I Y (e.comp g).f (e.comp g).send p j U := by
  obtain ⟨i,hi,hp,hu,_⟩ := h
  obtain ⟨k,hk,hq,hv,d⟩ := h'
  have mark : g.f (e.f k) = j := by
    rw [hk,← hi,g.origin]
  have img : pull (e.comp g).f '' U = pull e.f '' (pull g.f '' U) := by
    rw [Set.image_image]
    rfl
  refine ⟨k,mark,?_,?_,?_⟩
  · change g.send (e.send (pull e.f (pull g.f p))) = p
    rw [hq,hp]
  · rw [img]
    have hh := congrArg (fun V => g.send '' V) hv
    change g.send '' (e.send '' (pull e.f '' (pull g.f '' U))) =
      g.send '' (pull g.f '' U) at hh
    rw [Set.image_image] at hh
    exact hh.trans hu
  · rw [img]
    exact d

theorem ident_danger {p j U} (h : Danger I p j U) :
    LiftedDanger I I (ident I).f (ident I).send p j U := by
  have img : pull (ident I).f '' U = U := by
    change id '' U = U
    exact Set.image_id U
  refine ⟨j,rfl,rfl,?_,?_⟩
  · rw [img]
    exact Set.image_id U
  · rw [img]
    exact h

end Embedding

variable {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

theorem twin_equal (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    {u v : X.coord → ℚ} (eq : left u = right v) : u = v := by
  funext i
  by_cases h : l i = r i
  · exact (hl.1 _ i).symm.trans ((congrFun eq (l i)).trans
      ((congrArg (right v) h).trans (hr.1 _ i)))
  have ul : left u (l i) = 0 := by
    by_contra hn
    have mem : l i ∈ Set.range r := by
      by_contra n
      exact hn (by rw [eq,hr.2 _ _ n])
    obtain ⟨j,e⟩ := mem
    have ij := congrArg D.fold e
    rw [D.right,D.left] at ij
    exact h (e.symm.trans (congrArg r ij))
  have vr : right v (r i) = 0 := by
    by_contra hn
    have mem : r i ∈ Set.range l := by
      by_contra n
      exact hn (by rw [← eq,hl.2 _ _ n])
    obtain ⟨j,e⟩ := mem
    have ij := congrArg D.fold e
    rw [D.left,D.right] at ij
    exact h ((congrArg l ij.symm).trans e)
  rw [hl.1] at ul
  rw [hr.1] at vr
  exact ul.trans vr.symm

theorem copy_embeddings
    (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    (spec : Y.spectrum = left '' X.spectrum ∪ right '' X.spectrum ∨
      ∃ p : X.coord → ℚ, ∃ j, l j ≠ r j ∧ p j ≠ 0 ∧
        Y.spectrum = (left '' X.spectrum ∪ right '' X.spectrum) ∪
          {left p + right p, -(left p + right p)}) :
    ∃ L R : Embedding X Y D.fold, L.f = l ∧ L.send = left ∧ R.f = r ∧ R.send = right := by
  have old : left '' X.spectrum ∪ right '' X.spectrum ⊆ Y.spectrum := by
    rcases spec with e | ⟨_,_,_,_,e⟩
    · rw [e]
    · rw [e]
      exact Set.subset_union_left
  have back : ∀ v ∈ Y.spectrum,
      v ∈ left '' (Set.univ : Set (X.coord → ℚ)) ∪ right '' Set.univ →
      v ∈ left '' X.spectrum ∪ right '' X.spectrum := by
    intro v hv image
    rcases spec with e | ⟨p,j,ne,nz,e⟩
    · rwa [← e]
    rw [e] at hv
    rcases hv with h | h
    · exact h
    have val := twin_values D hl hr p j ne
    exfalso
    apply ne
    apply old_single D hl hr image j
    · rcases (show v = left p + right p ∨ v = -(left p + right p) from h) with rfl | rfl
      · rwa [val.1]
      · rwa [Pi.neg_apply,neg_ne_zero,val.1]
    · rcases (show v = left p + right p ∨ v = -(left p + right p) from h) with rfl | rfl
      · rwa [val.2]
      · rwa [Pi.neg_apply,neg_ne_zero,val.2]
  have el : ∀ u, left u ∈ Y.spectrum ↔ u ∈ X.spectrum := by
    intro u
    refine ⟨?_, fun hu => old (Or.inl ⟨u,hu,rfl⟩)⟩
    intro hu
    rcases back _ hu (Or.inl ⟨u,Set.mem_univ _,rfl⟩) with ⟨v,hv,e⟩|⟨v,hv,e⟩
    · exact hl.injective e ▸ hv
    · exact twin_equal D hl hr e.symm ▸ hv
  have er : ∀ u, right u ∈ Y.spectrum ↔ u ∈ X.spectrum := by
    intro u
    refine ⟨?_, fun hu => old (Or.inr ⟨u,hu,rfl⟩)⟩
    intro hu
    rcases back _ hu (Or.inr ⟨u,Set.mem_univ _,rfl⟩) with ⟨v,hv,e⟩|⟨v,hv,e⟩
    · exact twin_equal D hl hr e ▸ hv
    · exact hr.injective e ▸ hv
  exact ⟨⟨l,left,hl,bl,D.left,el⟩,⟨r,right,hr,br,D.right,er⟩,rfl,rfl,rfl,rfl⟩

#print axioms Embedding.comp_danger
#print axioms copy_embeddings
end E949.History


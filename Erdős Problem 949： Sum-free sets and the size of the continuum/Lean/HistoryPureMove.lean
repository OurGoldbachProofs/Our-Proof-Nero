import HistoryPure

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical
variable {α : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

def PureReturn (X : Frame α) (kind : X.coord → Option Bool) : Prop :=
  ∀ p j U, Danger X p j U → ¬ Mixed kind p →
    ∃ V, Danger (pureFrame X kind) p j V ∧
      ∀ i, X.ht i ≤ rank X.ht X.pair (active V) → X.ht i ≤ rank X.ht X.pair (active U)

theorem lower_table {U V : Set (X.coord → ℚ)}
    (hl : Relabels l left) (bl : Branch X Y Set.univ l)
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True
      (rank Y.ht Y.pair (active (left '' U))))
    (bound : ∀ i, X.ht i ≤ rank X.ht X.pair (active V) → X.ht i ≤ rank X.ht X.pair (active U)) :
    CopyTable Set.univ l r Y.ht Y.pair Y.closure True
      (rank Y.ht Y.pair (active (left '' V))) := by
  refine ⟨T.left,T.right,T.overlap,T.avoid,T.cross,T.same,?_⟩
  intro hs i hi h
  apply T.low hs i hi
  rw [hl.active_image] at h ⊢
  have high : X.ht i ≤ rank X.ht X.pair (active V) := by
    exact le_of_not_gt (fun hh => h.not_gt ((bl.comparison i hi _ (fun _ _ => Set.mem_univ _)).mp hh))
  exact le_of_not_gt (fun hh => (bound i high).not_gt
    ((bl.comparison i hi _ (fun _ _ => Set.mem_univ _)).mpr hh))

theorem weak_table {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True level) :
    CopyTable Set.univ l r Y.ht Y.pair Y.closure False ⊥ :=
  ⟨T.left,T.right,T.overlap,T.avoid,
   fun i hi j hj k hk _ => T.cross i hi j hj k hk (Or.inl trivial),
   fun no => no.elim,fun no => no.elim⟩

omit [LinearOrder α] [OrderBot α] in
theorem full_coverage (D : Twin l r) :
    (Set.univ : Set Y.coord) = (l '' Set.univ) ∪ (r '' Set.univ) := by
  rw [Set.image_univ,Set.image_univ]
  ext a
  constructor
  · intro _
    rcases D.cover a with e|e
    · exact Or.inl ⟨_,e⟩
    · exact Or.inr ⟨_,e⟩
  · exact fun _ => Set.mem_univ _

variable (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    (kind : X.coord → Option Bool)
include D hl hr bl br

theorem pure_I (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure False ⊥)
    (spec : Y.spectrum = left '' X.spectrum ∪ right '' X.spectrum) :
    fullMove (pureFrame X kind) (pureFrame Y (kind ∘ D.fold)) := by
  refine ⟨l,r,left,right,hl,hr,⟨bl.order,bl.comparison,bl.closure⟩,
    ⟨br.order,br.comparison,br.closure⟩,full_coverage D,Or.inl ⟨T,?_⟩⟩
  change Y.spectrum ∩ {u | ¬ Mixed (kind ∘ D.fold) u} =
    left '' (pureFrame X kind).spectrum ∪ right '' (pureFrame X kind).spectrum
  rw [spec]
  exact pure_old D hl hr kind X.spectrum

theorem pure_II_mixed {level : α} {p : X.coord → ℚ}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True level)
    (spec : Y.spectrum = (left '' X.spectrum ∪ right '' X.spectrum) ∪
      {left p + right p, -(left p + right p)})
    (mixed : Mixed kind p) :
    fullMove (pureFrame X kind) (pureFrame Y (kind ∘ D.fold)) := by
  refine ⟨l,r,left,right,hl,hr,⟨bl.order,bl.comparison,bl.closure⟩,
    ⟨br.order,br.comparison,br.closure⟩,full_coverage D,Or.inl ⟨weak_table T,?_⟩⟩
  change Y.spectrum ∩ {u | ¬ Mixed (kind ∘ D.fold) u} =
    left '' (pureFrame X kind).spectrum ∪ right '' (pureFrame X kind).spectrum
  rw [spec,Set.union_inter_distrib_right,pure_fork D hl hr]
  have e : {u | (u = left p + right p ∨ u = -(left p + right p)) ∧ ¬ Mixed kind p} = ∅ := by
    ext
    simp [mixed]
  rw [e,Set.union_empty]
  exact pure_old D hl hr kind X.spectrum

theorem pure_II_pure {p : X.coord → ℚ} {j : X.coord} {U V : Set (X.coord → ℚ)}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True
      (rank Y.ht Y.pair (active (left '' U))))
    (priv : j ∈ petal Set.univ l r)
    (spec : Y.spectrum = (left '' X.spectrum ∪ right '' X.spectrum) ∪
      {left p + right p, -(left p + right p)})
    (pureP : ¬ Mixed kind p)
    (danger : Danger (pureFrame X kind) p j V)
    (bound : ∀ i, X.ht i ≤ rank X.ht X.pair (active V) → X.ht i ≤ rank X.ht X.pair (active U)) :
    fullMove (pureFrame X kind) (pureFrame Y (kind ∘ D.fold)) := by
  refine ⟨l,r,left,right,hl,hr,⟨bl.order,bl.comparison,bl.closure⟩,
    ⟨br.order,br.comparison,br.closure⟩,full_coverage D,
    Or.inr ⟨p,j,V,danger,priv,lower_table (X := X) (Y := Y) (U := U) (V := V) hl bl T bound,?_⟩⟩
  change Y.spectrum ∩ {u | ¬ Mixed (kind ∘ D.fold) u} =
    (left '' (pureFrame X kind).spectrum ∪ right '' (pureFrame X kind).spectrum) ∪
      {left p + right p, -(left p + right p)}
  rw [spec,Set.union_inter_distrib_right,pure_fork D hl hr,pure_old D hl hr]
  have e : {u | (u = left p + right p ∨ u = -(left p + right p)) ∧ ¬ Mixed kind p} =
      {left p + right p, -(left p + right p)} := by
    ext
    simp [pureP]
  rw [e]
  <;> rfl

theorem pure_step (ret : PureReturn X kind)
    (move : (CopyTable Set.univ l r Y.ht Y.pair Y.closure False ⊥ ∧
      Y.spectrum = (left '' X.spectrum) ∪ (right '' X.spectrum)) ∨
     ∃ p j U, Danger X p j U ∧ j ∈ petal Set.univ l r ∧
       CopyTable Set.univ l r Y.ht Y.pair Y.closure True
         (rank Y.ht Y.pair (active (left '' U))) ∧
       Y.spectrum = ((left '' X.spectrum) ∪ (right '' X.spectrum)) ∪
         {left p + right p, -(left p + right p)}) :
    fullMove (pureFrame X kind) (pureFrame Y (kind ∘ D.fold)) := by
  rcases move with ⟨T,spec⟩|⟨p,j,U,d,priv,T,spec⟩
  · exact pure_I D hl hr bl br kind T spec
  · by_cases mixed : Mixed kind p
    · exact pure_II_mixed D hl hr bl br kind T spec mixed
    · obtain ⟨V,dv,hv⟩ := ret p j U d mixed
      exact pure_II_pure D hl hr bl br kind T priv spec mixed dv hv

#print axioms pure_step
end E949.History

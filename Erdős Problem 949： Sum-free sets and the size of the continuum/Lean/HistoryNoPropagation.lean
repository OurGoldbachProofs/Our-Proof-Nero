import HistoryMixedNew
import HistoryLocatedMixed
import HistoryPureNew
import HistoryPureNewOrigin

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α σ : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

variable {I : Frame α} {src : X.coord → I.coord} {side : I.coord → Option Bool}
  {A B : Set (I.coord → ℚ)} {x y : I.coord → ℚ} {xi eta : I.coord}


theorem valid_with_new
    {edge : X.coord → X.coord → Prop}
    (valid : Valid X edge src (admissibleSources side xi)) (gx : Good (full X))
    {p : X.coord → ℚ} {j : X.coord} {U : Set (X.coord → ℚ)}
    (danger : Danger X p j U)
    (D : Twin l r) {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True level)
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    (spec : Y.spectrum = (left '' X.spectrum ∪ right '' X.spectrum) ∪
      {left p + right p, -(left p + right p)}) :
    Valid Y (fun a b => edge (D.fold a) (D.fold b) ∧
      (True ∨ together (D.side a) (D.side b))) (src ∘ D.fold) (admissibleSources side xi) := by
  apply valid.extend hl hr bl br T D
  intro w hw
  rw [spec] at hw
  rcases hw with (hw|hw)|hw
  · exact Or.inl hw
  · exact Or.inr (Or.inl hw)
  · exact Or.inr (Or.inr ⟨p,⟨trivial,valid.danger gx danger⟩,hw⟩)

/-- Any witness with a mixed test point uses only old points.  The
    difference in the input retains the original ordering of its two trees. -/
theorem old_tests_of_mixed
    (g : InitialGeometry I.ht I.pair side A B x y xi eta)
    (initial : I.spectrum = initialSpectrum A B x y side)
    (gi : Good (full I))
    (cross : ∀ i, side i = some false → ∀ j, side j = some true →
      ∀ r, side r = none → I.ht r ≤ rank I.ht I.pair {i,j})
    {zeta : I.coord} (seed : Seed I.ht I.pair I.closure side x y xi zeta)
    (origins : HasOrigins I X src side)
    {edge : X.coord → X.coord → Prop}
    (valid : Valid X edge src (admissibleSources side xi)) (gx : Good (full X))
    {p : X.coord → ℚ} {j : X.coord} {U : Set (X.coord → ℚ)}
    (danger : Danger X p j U) (loc : Located I X src side)
    (D : Twin l r)
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True
      (rank Y.ht Y.pair (active (left '' U))))
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    (ne : l j ≠ r j)
    (spec : Y.spectrum = (left '' X.spectrum ∪ right '' X.spectrum) ∪
      {left p + right p, -(left p + right p)})
    (gy : Good (full Y))
    {V : Set (Y.coord → ℚ)} {q u v : Y.coord → ℚ} {k : Y.coord} {a b : ℚ}
    (d' : Danger Y q k V) (hx : Mix q V u a) (hy : Mix q V v b)
    (hd : u-v ∈ Y.spectrum)
    (mix : ∃ w ∈ tests q V (u-v), Mixed (side ∘ (src ∘ D.fold)) w) :
    tests q V (u-v) ⊆ left '' X.spectrum ∪ right '' X.spectrum := by
  obtain ⟨mark,small,hu,_,hp,neg,_⟩ := d'
  obtain ⟨d,hds,c,orient,pos,lt,out,_⟩ :=
    ordered_witness Y.ht Y.pair gy.2.2 gy.1 gy.2.1 mark small hu hp neg hx hy hd
  have h : OrientedPair Y.ht Y.pair Y.spectrum V q d k c :=
    ⟨mark,small,hu,hp,hds,pos,lt,out⟩
  have transport : ∀ t ∈ tests q V (u-v), t ∈ tests q V d ∨ -t ∈ tests q V d := by
    rintro t (rfl|⟨w,hw,rfl⟩)
    · rcases orient with ⟨e,_⟩|⟨e,_⟩
      · exact Or.inl (Or.inl e.symm)
      · exact Or.inr (Or.inl ((neg_sub u v).trans e.symm))
    · exact Or.inl (Or.inr ⟨w,hw,rfl⟩)
  intro t ht
  have mem : t ∈ Y.spectrum := by
    rcases ht with rfl|⟨w,hw,rfl⟩
    · exact hd
    · exact hp w hw
  rw [spec] at mem
  rcases mem with old|hs
  · exact old
  exfalso
  let s := left p + right p
  have sign : t = s ∨ t = -s := hs
  have new : ∃ w ∈ tests q V d, w = s ∨ w = -s := by
    rcases transport t ht with h'|h'
    · exact ⟨t,h',sign⟩
    · refine ⟨-t,h',?_⟩
      rcases sign with es|es
      · exact Or.inr (congrArg Neg.neg es)
      · exact Or.inl ((congrArg Neg.neg es).trans (neg_neg s))
  by_cases m : Mixed (side ∘ src) p
  · exact no_mixed_new g initial gi cross origins valid gx danger m
      (loc.mixed valid gx danger m) D T hl hr bl br ne spec h new
  have info : ∀ w ∈ X.spectrum, Mixed (side ∘ src) w → MixedFacts X src side xi w :=
    fun w hw mw => origin_facts seed g initial gi cross (origins w hw mw)
  have pureTests := pure_new_tests D T hl hr bl br ne danger.1 spec g.left info m
    (valid_with_new valid gx danger D T hl hr bl br spec) h new
  obtain ⟨w,hw,mw⟩ := mix
  rcases transport w hw with h'|h'
  · exact pureTests w h' mw
  · exact pureTests (-w) h' (by simpa only [Mixed,Pi.neg_apply,ne_eq,neg_eq_zero] using mw)

theorem stepLift_I
    {edge : X.coord → X.coord → Prop}
    (_valid : Valid X edge src (admissibleSources side xi)) (gx : Good (full X))
    (D : Twin l r)
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure False ⊥)
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    (spec : Y.spectrum = left '' X.spectrum ∪ right '' X.spectrum)
    (gy : Good (full Y)) :
    ∀ p j U, Danger Y p j U → Mixed (side ∘ (src ∘ D.fold)) p →
      LiftedDanger X Y l left p j U ∨ LiftedDanger X Y r right p j U := by
  intro p j U danger _
  obtain ⟨u,v,a,b,hx,hy,hd⟩ := danger.2.2.2.2.2.2.2
  refine old_danger gx gy D T hl hr bl br (by rw [spec]) danger hx hy ?_
  rw [← spec]
  rintro w (rfl|⟨w,hw,rfl⟩)
  · exact hd
  · exact danger.2.2.2.2.1 w hw

theorem stepLift_II
    (g : InitialGeometry I.ht I.pair side A B x y xi eta)
    (initial : I.spectrum = initialSpectrum A B x y side)
    (gi : Good (full I))
    (cross : ∀ i, side i = some false → ∀ j, side j = some true →
      ∀ r, side r = none → I.ht r ≤ rank I.ht I.pair {i,j})
    {zeta : I.coord} (seed : Seed I.ht I.pair I.closure side x y xi zeta)
    (origins : HasOrigins I X src side)
    {edge : X.coord → X.coord → Prop}
    (valid : Valid X edge src (admissibleSources side xi)) (gx : Good (full X))
    {p : X.coord → ℚ} {j : X.coord} {U : Set (X.coord → ℚ)}
    (danger : Danger X p j U) (loc : Located I X src side)
    (D : Twin l r)
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True
      (rank Y.ht Y.pair (active (left '' U))))
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    (ne : l j ≠ r j)
    (spec : Y.spectrum = (left '' X.spectrum ∪ right '' X.spectrum) ∪
      {left p + right p, -(left p + right p)})
    (gy : Good (full Y)) :
    ∀ q k V, Danger Y q k V → Mixed (side ∘ (src ∘ D.fold)) q →
      LiftedDanger X Y l left q k V ∨ LiftedDanger X Y r right q k V := by
  intro q k V next mq
  obtain ⟨u,v,a,b,hx,hy,hd⟩ := next.2.2.2.2.2.2.2
  have sub : left '' X.spectrum ∪ right '' X.spectrum ⊆ Y.spectrum := by
    rw [spec]
    exact Set.subset_union_left
  refine old_danger gx gy D T hl hr bl br sub next hx hy
    (old_tests_of_mixed g initial gi cross seed origins valid gx danger loc
      D T hl hr bl br ne spec gy next hx hy hd ?_)
  by_contra no
  have validY := valid_with_new valid gx danger D T hl hr bl br spec
  have pureTest : ∀ t ∈ tests q V (u-v),
      clique (fun i j => together (side (src (D.fold i))) (side (src (D.fold j)))) t := by
    intro t ht
    exact no_mixed_support (side ∘ (src ∘ D.fold)) t (fun hm => no ⟨t,ht,hm⟩)
  obtain ⟨hj,small,hu,_,hp,neg,_⟩ := next
  have pure := (witness_graph Y.ht Y.pair gy.2.2 gy.1 gy.2.1 hj small hu hp neg hx hy hd
    validY.1 validY.2).2.1 side (fun _ _ _ ha => ha.1) pureTest
  obtain ⟨⟨i,hi,pi⟩,⟨z,hz,pz⟩⟩ := mq
  have sep := pure i z pi pz
  simp only [Function.comp_apply] at hi hz
  simp [together,hi,hz] at sep

#print axioms old_tests_of_mixed
#print axioms stepLift_I
#print axioms stepLift_II
end E949.History

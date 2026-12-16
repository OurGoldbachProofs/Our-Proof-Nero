import Q484.JointCrystal.CurveLocalSectionPull

open CategoryTheory AlgebraicGeometry
namespace Q484.JointCrystal
open Q484.Geometry
variable {K : Type} [Field K] {G H A X : Over (Spec (.of K))}

def curveHasSections (p : G ⟶ A) : Prop :=
  ∀ a : A.left, ∃ V : A.left.Opens, a ∈ V ∧ ∃ s : openSource A V ⟶ G,
    s ≫ p = openArrow A V

theorem curveHasSections.pullback {p : G ⟶ A} {q : H ⟶ A} {f : X ⟶ G} {g : X ⟶ H}
    (h : curveHasSections p) (sq : IsPullback f g p q) : curveHasSections g := by
  intro x
  obtain ⟨U,hU,t,ht⟩ := curve_local_section_pullback p h q x
  exact ⟨U,hU,sq.lift t (openArrow H U) ht,sq.lift_snd _ _ _⟩

private theorem curve_restrict_section {p : G ⟶ A} {U V : A.left.Opens} (h : U ≤ V)
    {s : openSource A V ⟶ G} (hs : s ≫ p = openArrow A V) :
    ∃ t : openSource A U ⟶ G, t ≫ p = openArrow A U := by
  have hr : Set.range U.ι ⊆ Set.range V.ι := by
    rw [U.range_ι,V.range_ι]
    exact h
  let z := IsOpenImmersion.lift V.ι U.ι hr
  have hz : z ≫ V.ι = U.ι := IsOpenImmersion.lift_fac _ _ _
  have hw : z ≫ (openSource A V).hom = (openSource A U).hom := by
    change z ≫ V.ι ≫ A.hom = U.ι ≫ A.hom
    rw [← Category.assoc,hz]
  let j : openSource A U ⟶ openSource A V := Over.homMk z hw
  refine ⟨j ≫ s,?_⟩
  rw [Category.assoc,hs]
  apply Over.OverMorphism.ext
  exact hz

theorem curveHasSections.fibre {p : G ⟶ A} {q : H ⟶ A} {f : X ⟶ G} {g : X ⟶ H}
    (hp : curveHasSections p) (hq : curveHasSections q) (sq : IsPullback f g p q) :
    curveHasSections (f ≫ p) := by
  intro x
  obtain ⟨U,hU,t,ht⟩ := hp x
  obtain ⟨V,hV,s,hs⟩ := hq x
  obtain ⟨t',ht'⟩ := curve_restrict_section (U := U ⊓ V) inf_le_left ht
  obtain ⟨s',hs'⟩ := curve_restrict_section (U := U ⊓ V) inf_le_right hs
  have comm := ht'.trans hs'.symm
  refine ⟨U ⊓ V,⟨hU,hV⟩,sq.lift t' s' comm,?_⟩
  rw [← Category.assoc,sq.lift_fst,ht']

end Q484.JointCrystal

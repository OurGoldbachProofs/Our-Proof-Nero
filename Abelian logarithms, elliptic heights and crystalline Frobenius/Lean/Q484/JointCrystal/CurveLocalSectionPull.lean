import Q484.Geometry.TorsorLocal
open CategoryTheory AlgebraicGeometry

namespace Q484.JointCrystal
open Q484.Geometry
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {G A X : Over (Spec (.of K))}

theorem curve_local_section_pullback (p : G ⟶ A)
    (sections : ∀ a : A.left, ∃ V : A.left.Opens, a ∈ V ∧ ∃
      (s : openSource A V ⟶ G), s ≫ p = openArrow A V)
    (f : X ⟶ A) (x : X.left) :
    ∃ U : X.left.Opens, x ∈ U ∧ ∃ t : openSource X U ⟶ G,
      t ≫ p = openArrow X U ≫ f := by
  obtain ⟨V,hV,s,hs⟩ := sections (f.left x)
  let U := f.left ⁻¹ᵁ V
  have hr : Set.range (U.ι ≫ f.left) ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨a,rfl⟩
    exact a.property
  let z := IsOpenImmersion.lift V.ι (U.ι ≫ f.left) hr
  have hz : z ≫ V.ι = U.ι ≫ f.left := IsOpenImmersion.lift_fac _ _ _
  have hw : z ≫ (openSource A V).hom = (openSource X U).hom := by
    change z ≫ V.ι ≫ A.hom = U.ι ≫ X.hom
    rw [← Category.assoc,hz,Category.assoc,Over.w]
  let j : openSource X U ⟶ openSource A V := Over.homMk z hw
  refine ⟨U,hV,j ≫ s,?_⟩
  rw [Category.assoc,hs]
  apply Over.OverMorphism.ext
  exact hz

end Q484.JointCrystal

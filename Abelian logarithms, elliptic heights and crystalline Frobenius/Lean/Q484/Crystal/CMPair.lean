import Q484.Crystal.Milne

namespace Q484.Crystal
open CategoryTheory

/-- Milne CM Corollary 7.10, pp.54–55: apply the equivalence to the
marked object, retaining the chosen endomorphism. -/
theorem descend_cm_pair {C D : Type*} [Category C] [Category D]
    (G : C ≌ D) (X : D) (u : X ⟶ X) :
    ∃ Y : C, ∃ v : Y ⟶ Y, ∃ e : G.functor.obj Y ≅ X,
      G.functor.map v ≫ e.hom = e.hom ≫ u := by
  refine ⟨G.inverse.obj X, G.inverse.map u, G.counitIso.app X, ?_⟩
  exact G.counitIso.hom.naturality u

/-- After potential good reduction (Milne CM Proposition 7.12), the
model on the descended side initially needs no chosen integral operator. -/
theorem specialize_cm_pair {C D S : Type*} [Category C] [Category D] [Category S]
    (G : C ⥤ D) (special : C ⥤ S)
    (hom : ∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => G.map f))
    {X Y : C} (u : X ⟶ X) (v : G.obj Y ⟶ G.obj Y)
    (e : G.obj X ≅ G.obj Y) (he : G.map u ≫ e.hom = e.hom ≫ v) :
    ∃ w : Y ⟶ Y, G.map w = v ∧ ∃ j : special.obj X ≅ special.obj Y,
      special.map u ≫ j.hom = j.hom ≫ special.map w := by
  obtain ⟨w, hw⟩ := (hom Y Y).2 v
  change G.map w = v at hw
  obtain ⟨i, hi, _⟩ := extend_marked_iso G hom u w e (by rw [hw, he])
  refine ⟨w, hw, special.mapIso i, ?_⟩
  change special.map u ≫ special.map i.hom = special.map i.hom ≫ special.map w
  rw [← special.map_comp, ← special.map_comp, hi.2]

end Q484.Crystal

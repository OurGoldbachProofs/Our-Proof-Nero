import Mathlib

namespace Q484.Crystal
open CategoryTheory

/-- Milne CM, Corollary 6.6 (p.49) supplies the bijectivity of the
generic-fibre functor on Hom for good models over the DVR.  After
Corollary 7.10 and Proposition 7.12 the two models and their endomorphisms
must be taken over the same finite extension before applying this lemma. -/
theorem extend_marked_iso {C D : Type*} [Category C] [Category D]
    (G : C ⥤ D)
    (hom : ∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => G.map f))
    {X Y : C} (u : X ⟶ X) (v : Y ⟶ Y)
    (e : G.obj X ≅ G.obj Y) (he : G.map u ≫ e.hom = e.hom ≫ G.map v) :
    ∃! i : X ≅ Y, G.map i.hom = e.hom ∧ u ≫ i.hom = i.hom ≫ v := by
  obtain ⟨f, hf⟩ := (hom X Y).2 e.hom
  obtain ⟨g, hg⟩ := (hom Y X).2 e.inv
  change G.map f = e.hom at hf
  change G.map g = e.inv at hg
  have hfg : f ≫ g = 𝟙 X := by
    apply (hom X X).1
    change G.map (f ≫ g) = G.map (𝟙 X)
    rw [G.map_comp, hf, hg, e.hom_inv_id, G.map_id]
  have hgf : g ≫ f = 𝟙 Y := by
    apply (hom Y Y).1
    change G.map (g ≫ f) = G.map (𝟙 Y)
    rw [G.map_comp, hf, hg, e.inv_hom_id, G.map_id]
  refine ⟨⟨f, g, hfg, hgf⟩, ⟨hf, ?_⟩, ?_⟩
  · apply (hom X Y).1
    change G.map (u ≫ f) = G.map (f ≫ v)
    rw [G.map_comp, G.map_comp, hf, he]
  · intro i hi
    apply Iso.ext
    exact (hom X Y).1 (hi.1.trans hf.symm)

end Q484.Crystal

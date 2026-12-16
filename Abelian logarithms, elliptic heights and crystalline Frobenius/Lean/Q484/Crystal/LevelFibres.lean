import Mathlib

namespace Q484.Crystal

open CategoryTheory

/-- For one fixed j, transport every ordered basis into a single
representative curve. Classifying isomorphisms need not be unique. -/
theorem finite_of_level_classification {C I : Type*} [Category C]
    (E : I → C) (T : C ⥤ Type*) [∀ i, Finite (T.obj (E i))]
    (P Q : ∀ i, T.obj (E i))
    (same : ∀ i j, Nonempty (E i ≅ E j))
    (fine : ∀ i j, ∀ f : E i ≅ E j,
      T.map f.hom (P i) = P j → T.map f.hom (Q i) = Q j → i = j) :
    Finite I := by
  classical
  cases isEmpty_or_nonempty I with
  | inl empty => exact inferInstance
  | inr nonempty =>
    obtain ⟨b⟩ := nonempty
    let f := fun i => Classical.choice (same i b)
    let encode := fun i => (T.map (f i).hom (P i), T.map (f i).hom (Q i))
    apply Finite.of_injective encode
    intro i j he
    apply fine i j ((f i).trans (f j).symm)
    · have h : T.map (f i).hom (P i) = T.map (f j).hom (P j) := congrArg Prod.fst he
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, ConcreteCategory.comp_apply, h]
      rw [← ConcreteCategory.comp_apply, ← T.map_comp, Iso.hom_inv_id, T.map_id, ConcreteCategory.id_apply]
    · have h : T.map (f i).hom (Q i) = T.map (f j).hom (Q j) := congrArg Prod.snd he
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, ConcreteCategory.comp_apply, h]
      rw [← ConcreteCategory.comp_apply, ← T.map_comp, Iso.hom_inv_id, T.map_id, ConcreteCategory.id_apply]

end Q484.Crystal


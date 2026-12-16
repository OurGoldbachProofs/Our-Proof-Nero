import Q484.HeightFull.CoordPoint

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Height

variable {O Ω A V : Type} [CommRing O] [Field Ω] [AddCommGroup A] [AddCommGroup V]
  {X : Scheme.{0}} (π : X ⟶ Spec (.of O)) (m : X ⟶ X) (hm : m ≫ π = π)
  (ρ : O →+* Ω) (N : ℕ) (k : A →+ V)
  (a : A ≃ {x : Spec (.of O) ⟶ X // x ≫ π = 𝟙 _})
  (b : V ≃ {x : Spec (.of Ω) ⟶ X // x ≫ π = Spec.map (CommRingCat.ofHom ρ)})
  (mult : ∀ v, (b (N • v)).val = (b v).val ≫ m)
  (base : ∀ u, (b (k u)).val = Spec.map (CommRingCat.ofHom ρ) ≫ (a u).val)

include hm mult base in
theorem fibrePoint_bijective (u : A) :
    ∃ e : {x : Spec (.of Ω) ⟶ pullback m (a u).val //
        x ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom ρ)} ≃ {v : V // N • v = k u},
      ∀ x, (b (e x).val).val = x.val ≫ pullback.fst _ _ := by
  let g (v : {v : V // N • v = k u}) :=
    pullback.lift (b v.val).val (Spec.map (CommRingCat.ofHom ρ))
      (show (b v.val).val ≫ m = Spec.map (CommRingCat.ofHom ρ) ≫ (a u).val by
        rw [← mult,v.property,base])
  let h : {v : V // N • v = k u} → {x : Spec (.of Ω) ⟶ pullback m (a u).val //
      x ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom ρ)} :=
    fun v => ⟨g v,pullback.lift_snd _ _ _⟩
  have hf (v) : (h v).val ≫ pullback.fst _ _ = (b v.val).val := pullback.lift_fst _ _ _
  have bi : Function.Bijective h := by
    constructor
    · intro v w he
      apply Subtype.ext
      apply b.injective
      apply Subtype.ext
      rw [← hf v,← hf w,he]
    · rintro ⟨x,hx⟩
      have he : (x ≫ pullback.fst m (a u).val) ≫ m =
          Spec.map (CommRingCat.ofHom ρ) ≫ (a u).val := by
        rw [Category.assoc,pullback.condition,← Category.assoc,hx]
      have hp : (x ≫ pullback.fst m (a u).val) ≫ π = Spec.map (CommRingCat.ofHom ρ) := by
        calc
          _ = ((x ≫ pullback.fst m (a u).val) ≫ m) ≫ π := by rw [Category.assoc _ m π,hm]
          _ = _ := by rw [he,Category.assoc,(a u).property,Category.comp_id]
      obtain ⟨v,hv⟩ := b.surjective ⟨_,hp⟩
      have hv' : (b v).val = x ≫ pullback.fst m (a u).val := congrArg Subtype.val hv
      have hd : N • v = k u := b.injective (Subtype.ext (by rw [mult,base,hv',he]))
      refine ⟨⟨v,hd⟩,Subtype.ext ?_⟩
      apply pullback.hom_ext
      · exact (hf _).trans hv'
      · exact (h _).property.trans hx.symm
  let e := Equiv.ofBijective h bi
  refine ⟨e.symm,fun x => ?_⟩
  have he : h (e.symm x) = x := e.apply_symm_apply x
  rw [← hf (e.symm x),he]

end Q484.Height


import Q484.HeightFull.FibrePoint

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Height

variable {O Ω A V : Type} [CommRing O] [Field Ω] [AddCommGroup A] [AddCommGroup V]
  {X : Scheme.{0}} (π : X ⟶ Spec (.of O)) (m : X ⟶ X) (hm : m ≫ π = π)
  (ρ : O →+* Ω) (N : ℕ) (k : A →+ V)
  (a : A ≃ {x : Spec (.of O) ⟶ X // x ≫ π = 𝟙 _})
  (b : V ≃ {x : Spec (.of Ω) ⟶ X // x ≫ π = Spec.map (CommRingCat.ofHom ρ)})
  (mult : ∀ v, (b (N • v)).val = (b v).val ≫ m)
  (base : ∀ u, (b (k u)).val = Spec.map (CommRingCat.ofHom ρ) ≫ (a u).val)

set_option maxHeartbeats 1800000 in
include hm mult base in
theorem etale_fibres_of_scheme [IsFinite m] [Etale m] : EtaleFibres ρ N k := by
  constructor
  intro u
  let Y := pullback m (a u).val
  let f : Y ⟶ Spec (.of O) := pullback.snd _ _
  have : IsFinite f := inferInstanceAs (IsFinite (pullback.snd m (a u).val))
  have : Etale f := inferInstanceAs (Etale (pullback.snd m (a u).val))
  have : IsAffine Y := isAffine_of_isAffineHom f
  letI : Algebra O Γ(Y, ⊤) := (coordMap f).toAlgebra
  letI : Algebra O Ω := ρ.toAlgebra
  refine ⟨Γ(Y, ⊤),inferInstance,inferInstance,coordMap_etale f,coordMap_finite f,?_⟩
  obtain ⟨e,he⟩ := fibrePoint_bijective π m hm ρ N k a b mult base u
  let sectionPoint (ψ : Γ(Y, ⊤) →ₐ[O] O) :=
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Y.isoSpec.inv
  have hs (ψ : Γ(Y, ⊤) →ₐ[O] O) : sectionPoint ψ ≫ f = 𝟙 _ := by
    unfold sectionPoint
    rw [Category.assoc,← coordMap_spec,← Spec.map_comp]
    have hid : CommRingCat.ofHom (coordMap f) ≫ CommRingCat.ofHom ψ.toRingHom =
        𝟙 (CommRingCat.of O) := CommRingCat.hom_ext (RingHom.ext ψ.commutes)
    rw [hid,Spec.map_id]
  have ht (ψ : Γ(Y, ⊤) →ₐ[O] O) :
      (sectionPoint ψ ≫ pullback.fst m (a u).val) ≫ π = 𝟙 _ := by
    calc
      _ = ((sectionPoint ψ ≫ pullback.fst m (a u).val) ≫ m) ≫ π := by rw [Category.assoc _ m π,hm]
      _ = _ := by
        rw [Category.assoc (sectionPoint ψ),pullback.condition,← Category.assoc (sectionPoint ψ)]
        change ((sectionPoint ψ ≫ f) ≫ (a u).val) ≫ π = _
        rw [hs,Category.id_comp,(a u).property]
  refine ⟨fun ψ => a.symm ⟨_,ht ψ⟩,(coordPoint f ρ).trans e,?_⟩
  intro ψ
  apply b.injective
  apply Subtype.ext
  rw [base,a.apply_symm_apply,Equiv.trans_apply,he]
  change Spec.map (CommRingCat.ofHom ρ) ≫ (sectionPoint ψ ≫ pullback.fst m (a u).val) =
    (Spec.map (CommRingCat.ofHom ψ.toRingHom ≫ CommRingCat.ofHom ρ) ≫ Y.isoSpec.inv) ≫ _
  unfold sectionPoint
  simp only [Spec.map_comp,Category.assoc]

end Q484.Height



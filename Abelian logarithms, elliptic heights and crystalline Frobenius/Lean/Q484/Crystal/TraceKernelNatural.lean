import Q484.Crystal.TraceSchemePull

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u
set_option maxHeartbeats 900000
variable {k D H : Type u} [Field k] [CommRing D] [CommRing H] [Algebra k D] [Algebra k H]
    {X : Scheme.{u}}

theorem trace_kernel_natural
    (ι : Spec (.of D) ⟶ X) [Mono ι] (tors : Spec (.of H) ⟶ X)
    (O : Spec (.of k) ⟶ X) (β N : X ⟶ X) (f : D →ₐ[k] H)
    (hf : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ι = tors ≫ β)
    (η : D →ₐ[k] k) (o : H →ₐ[k] k) (i : D →ₐ[k] D) (j : H →ₐ[k] H)
    (hη : Spec.map (CommRingCat.ofHom η.toRingHom) ≫ ι = O)
    (ho : Spec.map (CommRingCat.ofHom o.toRingHom) ≫ tors = O)
    (hi : Spec.map (CommRingCat.ofHom i.toRingHom) ≫ ι = ι ≫ N)
    (hj : Spec.map (CommRingCat.ofHom j.toRingHom) ≫ tors = tors ≫ N)
    (hO : O ≫ β = O) (hN : N ≫ β = β ≫ N) :
    (∀ r, o (f r) = η r) ∧ (∀ r, j (f r) = f (i r)) := by
  have e : CommRingCat.ofHom f.toRingHom ≫ CommRingCat.ofHom o.toRingHom =
      CommRingCat.ofHom η.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono ι).mp
    rw [Spec.map_comp,Category.assoc,hf,← Category.assoc,ho,hO,hη]
  have a : CommRingCat.ofHom f.toRingHom ≫ CommRingCat.ofHom j.toRingHom =
      CommRingCat.ofHom i.toRingHom ≫ CommRingCat.ofHom f.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono ι).mp
    rw [Spec.map_comp,Spec.map_comp,Category.assoc,Category.assoc,hf,hi,
      ← Category.assoc,hj,← Category.assoc,hf,Category.assoc,Category.assoc,hN]
  exact ⟨fun r => ConcreteCategory.congr_hom e r,fun r => ConcreteCategory.congr_hom a r⟩

theorem trace_kernel_inverse
    (ι : Spec (.of D) ⟶ X) [Mono ι] (O : Spec (.of k) ⟶ X) (N : X ⟶ X)
    (η : D →ₐ[k] k) (i : D →ₐ[k] D)
    (hη : Spec.map (CommRingCat.ofHom η.toRingHom) ≫ ι = O)
    (hi : Spec.map (CommRingCat.ofHom i.toRingHom) ≫ ι = ι ≫ N)
    (hO : O ≫ N = O) (hN : N ≫ N = 𝟙 X) :
    (∀ r, i (i r) = r) ∧ (∀ r, η (i r) = η r) := by
  have e : CommRingCat.ofHom i.toRingHom ≫ CommRingCat.ofHom i.toRingHom =
      𝟙 (CommRingCat.of D) := by
    apply Spec.map_injective
    apply (cancel_mono ι).mp
    rw [Spec.map_comp,Spec.map_id,Category.assoc,hi,← Category.assoc,hi,
      Category.assoc,hN,Category.comp_id,Category.id_comp]
  have a : CommRingCat.ofHom i.toRingHom ≫ CommRingCat.ofHom η.toRingHom =
      CommRingCat.ofHom η.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono ι).mp
    rw [Spec.map_comp,Category.assoc,hi,← Category.assoc,hη,hO]
  exact ⟨fun r => ConcreteCategory.congr_hom e r,fun r => ConcreteCategory.congr_hom a r⟩

end Q484.Crystal

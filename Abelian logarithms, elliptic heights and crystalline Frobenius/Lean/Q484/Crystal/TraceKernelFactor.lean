import Q484.Crystal.TraceSchemePull

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u
set_option maxHeartbeats 1100000

theorem trace_kernel_factor {k D H : Type u} [Field k] [CommRing D] [CommRing H]
    [Algebra k D] [Algebra k H] {X : Scheme.{u}}
    (ι : Spec (.of D) ⟶ X) [Mono ι] (O : Spec (.of k) ⟶ X)
    (β δ n : X ⟶ X) (comp : β ≫ δ = n)
    (ker : IsPullback ι (Spec.map (CommRingCat.ofHom (algebraMap k D))) δ O)
    (tors : Spec (.of H) ⟶ X)
    (kill : tors ≫ n = Spec.map (CommRingCat.ofHom (algebraMap k H)) ≫ O) :
    ∃! f : D →ₐ[k] H, Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ι = tors ≫ β := by
  have e : (tors ≫ β) ≫ δ = Spec.map (CommRingCat.ofHom (algebraMap k H)) ≫ O := by
    rw [Category.assoc,comp,kill]
  let π := ker.lift (tors ≫ β) (Spec.map (CommRingCat.ofHom (algebraMap k H))) e
  have hπ : π ≫ Spec.map (CommRingCat.ofHom (algebraMap k D)) =
      Spec.map (CommRingCat.ofHom (algebraMap k H)) := by
    unfold π
    simp
  have hι : π ≫ ι = tors ≫ β := by
    unfold π
    simp
  refine ⟨traceSchemePull π hπ,by dsimp only; rw [traceSchemePull_spec,hι],?_⟩
  intro g hg
  have h : CommRingCat.ofHom g.toRingHom =
      CommRingCat.ofHom (traceSchemePull π hπ).toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono ι).mp
    rw [traceSchemePull_spec,hι,hg]
  exact AlgHom.ext fun r => ConcreteCategory.congr_hom h r

theorem trace_kernel_factor_point {k D H T : Type u} [Field k] [CommRing D] [CommRing H]
    [CommRing T] [Algebra k D] [Algebra k H] [Algebra k T] {X : Scheme.{u}}
    (ι : Spec (.of D) ⟶ X) [Mono ι] (O : Spec (.of k) ⟶ X)
    (β : X ⟶ X) (tors : Spec (.of H) ⟶ X)
    (η : D →ₐ[k] k) (unit : Spec.map (CommRingCat.ofHom η.toRingHom) ≫ ι = O)
    (f : D →ₐ[k] H) (hf : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ι = tors ≫ β)
    (v : H →ₐ[k] T) :
    v.comp f = (Algebra.ofId k T).comp η ↔
      Spec.map (CommRingCat.ofHom v.toRingHom) ≫ tors ≫ β =
        Spec.map (CommRingCat.ofHom (algebraMap k T)) ≫ O := by
  have e : Spec.map (CommRingCat.ofHom (v.comp f).toRingHom) ≫ ι =
      Spec.map (CommRingCat.ofHom v.toRingHom) ≫ tors ≫ β := by
    change Spec.map (CommRingCat.ofHom f.toRingHom ≫ CommRingCat.ofHom v.toRingHom) ≫ ι = _
    rw [Spec.map_comp,Category.assoc,hf]
  have e' : Spec.map (CommRingCat.ofHom ((Algebra.ofId k T).comp η).toRingHom) ≫ ι =
      Spec.map (CommRingCat.ofHom (algebraMap k T)) ≫ O := by
    change Spec.map (CommRingCat.ofHom η.toRingHom ≫ CommRingCat.ofHom (algebraMap k T)) ≫ ι = _
    rw [Spec.map_comp,Category.assoc,unit]
  rw [← e,← e']
  constructor
  · intro h
    rw [h]
  · intro h
    have hh := Spec.map_injective ((cancel_mono ι).mp h)
    exact AlgHom.ext fun r => ConcreteCategory.congr_hom hh r

end Q484.Crystal



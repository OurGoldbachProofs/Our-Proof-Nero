import Q484.Crystal.TraceSchemePull

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u
set_option maxHeartbeats 1100000

theorem trace_torsion_factor {k H T : Type u} [Field k] [CommRing H] [CommRing T]
    [Algebra k H] [Algebra k T] {X : Scheme.{u}}
    (tors : Spec (.of H) ⟶ X) (O : Spec (.of k) ⟶ X)
    (β δ n : X ⟶ X) (comp : β ≫ δ = n) (zero : O ≫ δ = O)
    (ker : IsPullback tors (Spec.map (CommRingCat.ofHom (algebraMap k H))) n O)
    (P : Spec (.of T) ⟶ X)
    (kill : P ≫ β = Spec.map (CommRingCat.ofHom (algebraMap k T)) ≫ O) :
    ∃! v : H →ₐ[k] T, Spec.map (CommRingCat.ofHom v.toRingHom) ≫ tors = P := by
  have e : P ≫ n = Spec.map (CommRingCat.ofHom (algebraMap k T)) ≫ O := by
    rw [← comp,← Category.assoc,kill,Category.assoc,zero]
  let π := ker.lift P (Spec.map (CommRingCat.ofHom (algebraMap k T))) e
  have hπ : π ≫ Spec.map (CommRingCat.ofHom (algebraMap k H)) =
      Spec.map (CommRingCat.ofHom (algebraMap k T)) := by
    unfold π
    simp
  have ht : π ≫ tors = P := by
    unfold π
    simp
  refine ⟨traceSchemePull π hπ, ?_, ?_⟩
  · dsimp only
    rw [traceSchemePull_spec,ht]
  intro g hg
  have h : CommRingCat.ofHom g.toRingHom =
      CommRingCat.ofHom (traceSchemePull π hπ).toRingHom := by
    apply Spec.map_injective
    rw [traceSchemePull_spec]
    apply ker.hom_ext
    · exact hg.trans ht.symm
    · rw [hπ,← Spec.map_comp]
      apply congrArg Spec.map
      ext a
      exact g.commutes a
  exact AlgHom.ext fun r => ConcreteCategory.congr_hom h r

end Q484.Crystal

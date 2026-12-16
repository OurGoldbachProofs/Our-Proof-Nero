import Q484.Geometry.LocalAffine

open CategoryTheory AlgebraicGeometry Filter
namespace Q484.Geometry
noncomputable section
universe u

abbrev specFamilySource (K B : Type u) [Field K] [CommRing B] [Algebra K B] :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K B)))

variable {K B L : Type u} [Field K] [CommRing B] [Algebra K B]
  [NontriviallyNormedField L] [Algebra K L]

def specFamily (φ : B →ₐ[K] L) :
    Over.mk (fieldSpecMap K L) ⟶ specFamilySource K B :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K B)) =
        Spec.map (CommRingCat.ofHom (algebraMap K L))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext k
    exact φ.commutes k)

theorem specFamily_left (φ : B →ₐ[K] L) :
    (specFamily φ).left = Spec.map (CommRingCat.ofHom φ.toRingHom) := rfl

attribute [local instance] fieldPointTopology

theorem specFamily_continuous {X : Type*} [TopologicalSpace X]
    (φ : X → (B →ₐ[K] L)) (h : ∀ b, Continuous (fun x => φ x b)) :
    Continuous (fun x => specFamily (φ x)) := by
  apply continuous_of_local_affine
  intro x
  refine ⟨CommRingCat.of B, 𝟙 (Spec (.of B)), fun z => (φ z).toRingHom,
    fun b => (h b).continuousAt, Eventually.of_forall fun z => ?_⟩
  exact Category.comp_id _

end
end Q484.Geometry

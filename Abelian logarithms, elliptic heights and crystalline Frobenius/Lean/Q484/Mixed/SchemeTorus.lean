import Q484.Mixed.TorusRing

open CategoryTheory AlgebraicGeometry

namespace Q484.Mixed
noncomputable section

variable (K : Type) [Field K] (R L : Type) [CommRing R] [CommRing L]
  [Algebra K R] [Algebra K L]

/-- The affine scheme over the base field corresponding to a K-algebra. -/
abbrev algebraSpec : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K R)))

def algebraSpecPoint (φ : R →ₐ[K] L) : algebraSpec K L ⟶ algebraSpec K R :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K R)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    exact φ.commutes a)

set_option backward.isDefEq.respectTransparency false in
theorem algebraSpecPoint_bijective : Function.Bijective (algebraSpecPoint K R L) := by
  constructor
  · intro φ ψ he
    have h : Spec.map (CommRingCat.ofHom φ.toRingHom) =
        Spec.map (CommRingCat.ofHom ψ.toRingHom) :=
      congrArg (fun p : algebraSpec K L ⟶ algebraSpec K R => p.left) he
    apply AlgHom.ext
    intro a
    exact ConcreteCategory.congr_hom (Spec.map_injective h) a
  · intro p
    obtain ⟨f, hf⟩ := Scheme.Spec.map_surjective
      (X := Opposite.op (CommRingCat.of L)) (Y := Opposite.op (CommRingCat.of R)) p.left
    change Spec.map f.unop = p.left at hf
    have hw := Over.w p
    change p.left ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) at hw
    rw [← hf, ← Spec.map_comp] at hw
    let φ : R →ₐ[K] L :=
      { f.unop.hom with
        commutes' := fun a => ConcreteCategory.congr_hom (Spec.map_injective hw) a }
    refine ⟨φ, ?_⟩
    apply Over.OverMorphism.ext
    exact hf

variable (Idx : Type)

abbrev schemeTorus : Over (Spec (.of K)) := algebraSpec K (torusRing K Idx)

/-- Points over any commutative K-algebra, including fields and dual numbers. -/
def schemeTorusPoints : (Idx → Lˣ) ≃ (algebraSpec K L ⟶ schemeTorus K Idx) :=
  (torusRepresentable (K := K) (ι := Idx) (L := L)).trans
    (Equiv.ofBijective _ (algebraSpecPoint_bijective K (torusRing K Idx) L))

theorem schemeTorusPoints_left (x : Idx → Lˣ) :
    (schemeTorusPoints K L Idx x).left =
      Spec.map (CommRingCat.ofHom (torusPoint (K := K) x).toRingHom) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem schemeTorusPoints_natural (φ : R →ₐ[K] L) (x : Idx → Rˣ) :
    algebraSpecPoint K R L φ ≫ schemeTorusPoints K R Idx x =
      schemeTorusPoints K L Idx (fun i => Units.map φ.toMonoidHom (x i)) := by
  have e : φ.comp (torusPoint (K := K) x) =
      torusPoint (K := K) (fun i => Units.map φ.toMonoidHom (x i)) := by
    apply (torusRepresentable (K := K) (ι := Idx) (L := L)).symm.injective
    funext i
    apply Units.ext
    change φ (torusPoint (K := K) x (torusVariable (i,true))) =
      torusPoint (K := K) (fun j => Units.map φ.toMonoidHom (x j)) (torusVariable (i,true))
    rw [torusPoint_var, torusPoint_var]
    rfl
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (torusPoint (K := K) x).toRingHom) = _
  rw [← Spec.map_comp]
  exact congrArg (fun f : torusRing K Idx →ₐ[K] L =>
    Spec.map (CommRingCat.ofHom f.toRingHom)) e

end
end Q484.Mixed

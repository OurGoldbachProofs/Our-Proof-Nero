import Q484.Geometry.Points

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry
noncomputable section

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]

def galoisArrow (σ : L ≃ₐ[K] L) :
    Over.mk (fieldSpecMap K L) ⟶ Over.mk (fieldSpecMap K L) :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K L)) =
        Spec.map (CommRingCat.ofHom (algebraMap K L))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact σ.commutes x)

lemma galoisArrow_one :
    galoisArrow (1 : L ≃ₐ[K] L) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map (𝟙 (CommRingCat.of L)) = 𝟙 _
  simp

lemma galoisArrow_mul (σ τ : L ≃ₐ[K] L) :
    galoisArrow (σ * τ) = galoisArrow σ ≫ galoisArrow τ := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (σ * τ).toRingEquiv.toRingHom) =
    Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom)
  rw [← Spec.map_comp]
  rfl

variable {E F : Over (Spec (.of K))} [GrpObj E] [GrpObj F]

instance fieldPointsAction :
    DistribMulAction (L ≃ₐ[K] L) (schemePoints E (Over.mk (fieldSpecMap K L))) where
  smul σ x := restrictPoints E (galoisArrow σ) x
  smul_zero σ := map_zero (restrictPoints E (galoisArrow σ))
  smul_add σ := map_add (restrictPoints E (galoisArrow σ))
  one_smul x := by
    change Additive.ofMul (galoisArrow (1 : L ≃ₐ[K] L) ≫ x.toMul) = x
    rw [galoisArrow_one, Category.id_comp]
    rfl
  mul_smul σ τ x := by
    exact congrArg Additive.ofMul ((congrArg (fun f => f ≫ x.toMul)
      (galoisArrow_mul σ τ)).trans (Category.assoc _ _ _))

def mapFieldPoints (f : E ⟶ F) [IsMonHom f] :
    schemePoints E (Over.mk (fieldSpecMap K L)) →+
      schemePoints F (Over.mk (fieldSpecMap K L)) where
  toFun x := Additive.ofMul (x.toMul ≫ f)
  map_zero' := congrArg Additive.ofMul
    (MonObj.one_comp (X := Over.mk (fieldSpecMap K L)) f)
  map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul f)

lemma mapFieldPoints_smul (f : E ⟶ F) [IsMonHom f] (σ : L ≃ₐ[K] L)
    (x : schemePoints E (Over.mk (fieldSpecMap K L))) :
    mapFieldPoints f (σ • x) = σ • mapFieldPoints f x :=
  congrArg Additive.ofMul (Category.assoc (galoisArrow σ) x.toMul f)

lemma smul_extendPoints (σ : L ≃ₐ[K] L)
    (x : schemePoints E (Over.mk (𝟙 (Spec (.of K))))) :
    σ • restrictPoints E (fieldPointArrow K L) x =
      restrictPoints E (fieldPointArrow K L) x := by
  have h : galoisArrow σ ≫ fieldPointArrow K L = fieldPointArrow K L := by
    apply Over.OverMorphism.ext
    exact Over.w (galoisArrow σ)
  change Additive.ofMul (galoisArrow σ ≫ fieldPointArrow K L ≫ x.toMul) =
    Additive.ofMul (fieldPointArrow K L ≫ x.toMul)
  rw [← Category.assoc, h]

end
end Q484.Geometry

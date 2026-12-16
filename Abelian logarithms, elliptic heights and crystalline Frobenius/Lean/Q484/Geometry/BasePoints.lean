import Q484.Geometry.Chart

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q484.Geometry
noncomputable section
variable {K : Type} [Field K]

abbrev ambientBase (A : Over (Spec (.of K))) (L : Type) [Field L] [Algebra K L] :=
  Over.mk (pullback.snd A.hom (fieldSpecMap K L))

variable {L : Type} [Field L] [Algebra K L] {A : Over (Spec (.of K))}

def ambientBasePoint (x : Over.mk (fieldSpecMap K L) ⟶ A) :
    fieldSource L ⟶ ambientBase A L :=
  Over.homMk (pullback.lift x.left (𝟙 _) (by rw [Over.w, Category.id_comp]; rfl))
    (pullback.lift_snd _ _ _)

@[simp] theorem ambientBasePoint_fst (x : Over.mk (fieldSpecMap K L) ⟶ A) :
    (ambientBasePoint x).left ≫ pullback.fst A.hom (fieldSpecMap K L) = x.left :=
  pullback.lift_fst _ _ _

@[simp] theorem ambientBasePoint_snd (x : Over.mk (fieldSpecMap K L) ⟶ A) :
    (ambientBasePoint x).left ≫ pullback.snd A.hom (fieldSpecMap K L) = 𝟙 _ :=
  Over.w (ambientBasePoint x)

def ambientForgetPoint (y : fieldSource L ⟶ ambientBase A L) :
    Over.mk (fieldSpecMap K L) ⟶ A :=
  Over.homMk (y.left ≫ pullback.fst A.hom (fieldSpecMap K L)) (by
    have h : y.left ≫ pullback.snd A.hom (fieldSpecMap K L) = 𝟙 _ := Over.w y
    rw [Category.assoc, pullback.condition, ← Category.assoc, h]
    exact Category.id_comp (fieldSpecMap K L))

def ambientPointEquiv (A : Over (Spec (.of K))) (L : Type) [Field L] [Algebra K L] :
    (Over.mk (fieldSpecMap K L) ⟶ A) ≃ (fieldSource L ⟶ ambientBase A L) where
  toFun := ambientBasePoint
  invFun := ambientForgetPoint
  left_inv x := Over.OverMorphism.ext (ambientBasePoint_fst x)
  right_inv y := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact ambientBasePoint_fst _
    · exact (ambientBasePoint_snd _).trans (Over.w y).symm

end
end Q484.Geometry


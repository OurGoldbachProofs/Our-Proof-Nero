import Q484.Geometry.Zariski
import Q484.Geometry.Tangent

open CategoryTheory AlgebraicGeometry

namespace Q484.Geometry

noncomputable section

universe u

variable {K : Type u} [Field K] (A : Over (Spec (.of K))) (e : fieldSource K ⟶ A)

namespace Lie

abbrev localRing := A.left.presheaf.stalk (pointSupport A e)

/-- Evaluation of germs at the rational point. -/
def augmentation : localRing A e →+* K :=
  ((A.left.presheaf.stalkCongr
    (.of_eq (show pointSupport A e = e.left (IsLocalRing.closedPoint K) from
      congrArg e.left (Subsingleton.elim (α := PrimeSpectrum K) _ _)))).hom ≫
    Scheme.stalkClosedPointTo e.left).hom

/-- Constants on the base pulled back to germs. -/
def constants : K →+* localRing A e :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ A.hom.appTop ≫
    A.left.presheaf.germ ⊤ (pointSupport A e) trivial).hom

abbrev localAlgebra : Algebra K (localRing A e) := (constants A e).toAlgebra

abbrev scalarModule : Module (localRing A e) K :=
  Module.compHom K (augmentation A e)

attribute [local instance] localAlgebra scalarModule

abbrev scalarComm : SMulCommClass K (localRing A e) K where
  smul_comm k a t := by
    change k * (augmentation A e a * t) = augmentation A e a * (k * t)
    exact mul_left_comm _ _ _

end Lie

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

/-- Tangent space at a rational point, used at the identity for the Lie algebra. -/
def lieSpace : Type u := Derivation K (Lie.localRing A e) K

instance lieAdd : AddCommGroup (lieSpace A e) := by
  unfold lieSpace
  infer_instance

instance lieModule : Module K (lieSpace A e) := by
  unfold lieSpace
  infer_instance

def Lie.eval : lieSpace A e →ₗ[K] (A.left.presheaf.stalk (pointSupport A e) → K) where
  toFun D := fun a => (show Derivation K (Lie.localRing A e) K from D) a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end

end Q484.Geometry




import Q484.Curve.AmbientDense
import Q484.Curve.AffineDenseTransfer
import Q484.Curve.FiniteTupleDense

namespace Q484.Curve
open Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
attribute [local instance] fieldPointTopology VectorExtension.ambientTopology

variable (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    {L : Type} [NontriviallyNormedField L] [CompleteSpace L] [Algebra F L]



theorem affine_dense (dense : DenseRange (algebraMap F L))
    (A : Type) [CommRing A] [Algebra F A] [Algebra.FiniteType F A] (x : A →ₐ[F] L) :
    (fun a => x a) ∈ closure (Set.range (fun e : A →ₐ[F] F => fun a => algebraMap F L (e a))) :=
  affine_dense_of_tuples F (fun x R hr => finite_tuple_dense F dense x R hr) A x

variable {F}

theorem scheme_dense_of_field (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom]
    (dense : DenseRange (algebraMap F L)) :
    DenseRange (fun r : fieldSource F ⟶ X => fieldPointArrow F L ≫ r) :=
  scheme_dense X (affine_dense F dense)

theorem ambient_dense_of_field {A : AbelianVariety F} (E : VectorExtension A)
    (dense : DenseRange (algebraMap F L)) :
    DenseRange (restrictPoints E.total (fieldPointArrow F L)) :=
  ambient_dense E (affine_dense F dense)

end Q484.Curve



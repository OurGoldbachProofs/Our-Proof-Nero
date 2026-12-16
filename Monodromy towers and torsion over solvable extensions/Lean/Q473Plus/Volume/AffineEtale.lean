import Q473Plus.Volume.Hartogs
import Q473Plus.Volume.LocalTopChange

open AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [Algebra ℂ X.functionField]
    (V : X.Opens) [Nonempty V] [Algebra ℂ Γ(X,V)]

theorem affine_generic_etale (h : IsAffineOpen V) :
    Algebra.FormallyEtale Γ(X,V) X.functionField := by
  letI := functionField_isFractionRing_of_isAffineOpen X V h
  exact Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors Γ(X,V))

theorem affine_generic_tower (h : ∀ z : ℂ, X.germToFunctionField V
    (algebraMap ℂ Γ(X,V) z) = algebraMap ℂ X.functionField z) :
    IsScalarTower ℂ Γ(X,V) X.functionField :=
  IsScalarTower.of_algebraMap_eq fun z => (h z).symm

noncomputable def affineGenericBasis (aff : IsAffineOpen V)
    (h : ∀ z : ℂ, X.germToFunctionField V
      (algebraMap ℂ Γ(X,V) z) = algebraMap ℂ X.functionField z) {d : ℕ}
    (B : Module.Basis (Fin d) Γ(X,V) (KaehlerDifferential ℂ Γ(X,V))) :
    Module.Basis (Fin d) X.functionField (KaehlerDifferential ℂ X.functionField) := by
  letI := affine_generic_etale X V aff
  letI := affine_generic_tower X V h
  exact localBasisAtGenericPoint X.functionField B

end Q473Plus.Volume.Cartier

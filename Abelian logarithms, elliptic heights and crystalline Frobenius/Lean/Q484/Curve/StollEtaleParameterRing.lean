import Mathlib
import Q484.Curve.StollParameterNonzero

namespace Q484.Curve
open Polynomial
set_option maxHeartbeats 400000

private theorem stollDVRUnramified {A R : Type} [CommRing A] [CommRing R]
    [IsLocalRing R] [Algebra A R] [Algebra.EssFiniteType A R]
    (p : R) (hp : ¬ IsUnit p) (hpA : ∃ a : A, algebraMap A R a = p)
    (res : ∀ r : R, ∃ c : A, p ∣ r - algebraMap A R c) :
    Algebra.FormallyUnramified A R := by
  let D := KaehlerDifferential.D A R
  let M : Submodule R (KaehlerDifferential A R) := ⊤
  have span : M ≤ IsLocalRing.maximalIdeal R • M := by
    change ⊤ ≤ _
    rw [← KaehlerDifferential.span_range_derivation A R]
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    obtain ⟨c,y,hy⟩ := res r
    have hD : D p = 0 := by
      obtain ⟨a,ha⟩ := hpA
      rw [← ha,D.map_algebraMap]
    have e := congrArg D hy
    rw [map_sub,D.map_algebraMap,sub_zero,D.leibniz,hD,smul_zero,add_zero] at e
    change D r ∈ _
    rw [e]
    exact Submodule.smul_mem_smul (show p ∈ IsLocalRing.maximalIdeal R from hp)
      (show D y ∈ M from trivial)
  have hz : M = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ Module.Finite.fg_top
    span (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  constructor
  refine subsingleton_of_forall_eq 0 fun v => ?_
  have hv : v ∈ M := trivial
  rw [hz,Submodule.mem_bot] at hv
  exact hv

private theorem stollEtaleAway {A B R : Type} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDomain B] [CommRing R] [Algebra A B] [Algebra B R]
    [Algebra A R] [IsScalarTower A B R] [Algebra.FinitePresentation A B]
    (P : Ideal B) [P.IsPrime] [IsLocalization.AtPrime R P]
    (hi : Function.Injective (algebraMap A B)) [Algebra.FormallyUnramified A R] :
    ∃ f ∉ P, Algebra.Etale A (Localization.Away f) := by
  letI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hi
  letI : Algebra.IsUnramifiedAt A P := Algebra.FormallyUnramified.of_equiv
    ((IsLocalization.algEquiv P.primeCompl R (Localization.AtPrime P)).restrictScalars A)
  obtain ⟨f,hf,hu⟩ := Algebra.exists_unramified_of_isUnramifiedAt (R := A) P
  letI : Module.Flat A (Localization.Away f) := Module.Flat.trans A B _
  exact ⟨f,hf,Algebra.Etale.of_formallyUnramified_of_flat⟩

variable {k : Type} [Field k] [IsAlgClosed k]


theorem stollEtaleParameterRing {B R : Type} [CommRing B] [IsDomain B] [CommRing R]
    [IsDomain R] [IsLocalRing R] [Algebra k B] [Algebra k R] [Algebra B R]
    [IsScalarTower k B R] [Algebra.Smooth k B]
    (P : Ideal B) [P.IsPrime] [IsLocalization.AtPrime R P]
    (t : B)
    (irr : Irreducible (algebraMap B R t))
    (res : ∀ y : R, ∃ c : k, algebraMap B R t ∣ y - algebraMap k R c) :
    letI := (Polynomial.aeval t : k[X] →ₐ[k] B).toRingHom.toAlgebra
    Algebra.FinitePresentation k[X] B ∧ ∃ f ∉ P, Algebra.Etale k[X] (Localization.Away f) := by
  letI := (Polynomial.aeval t : k[X] →ₐ[k] B).toRingHom.toAlgebra
  have : IsScalarTower k k[X] B :=
    IsScalarTower.of_algebraMap_eq fun a => ((Polynomial.aeval t : k[X] →ₐ[k] B).commutes a).symm
  have : Algebra.FinitePresentation k[X] B :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation k k[X] _
  letI : Algebra k[X] R :=
    (algebraMap B R).comp (algebraMap k[X] B) |>.toAlgebra
  have : IsScalarTower k[X] B R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType B R := .of_isLocalization _ P.primeCompl
  have : Algebra.EssFiniteType k[X] R := .comp k[X] B _
  have : Algebra.FormallyUnramified k[X] R := by
    apply stollDVRUnramified (algebraMap B R t) irr.not_isUnit
    · refine ⟨X,?_⟩
      change algebraMap B R (Polynomial.aeval t (X : k[X])) = algebraMap B R t
      rw [Polynomial.aeval_X]
    · intro r
      obtain ⟨c,hc⟩ := res r
      refine ⟨Polynomial.C c,?_⟩
      change algebraMap B R t ∣ r - algebraMap B R (Polynomial.aeval t (Polynomial.C c))
      rw [Polynomial.aeval_C,← IsScalarTower.algebraMap_apply k B R]
      exact hc
  have hi : Function.Injective (algebraMap k[X] B) := by
    apply (transcendental_iff_injective (R := k) (x := t)).mp
    intro ha
    let F := FractionRing R
    have alg : IsAlgebraic k (algebraMap B R t) := ha.algHom (IsScalarTower.toAlgHom k B R)
    have h := alg.algHom (IsScalarTower.toAlgHom k R F)
    have sur : Function.Bijective (algebraMap k (algebraicClosure k F)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    obtain ⟨b,hb⟩ := sur.2 ⟨_,mem_algebraicClosure_iff.mpr h⟩
    exact stollIrreducibleNonconstant k F (algebraMap B R t) irr
      ⟨b,congrArg (fun w : algebraicClosure k F => (w : F)) hb⟩
  exact ⟨inferInstance,stollEtaleAway (R := R) P hi⟩

end Q484.Curve

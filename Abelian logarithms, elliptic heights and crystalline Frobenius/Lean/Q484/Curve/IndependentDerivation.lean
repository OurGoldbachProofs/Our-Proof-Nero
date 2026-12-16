import Mathlib

namespace Q484.Curve
open MvPolynomial TrivSqZeroExt
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {F K : Type*} {g : ℕ} [Field F] [Field K] [Algebra F K]

/-- Localizing the polynomial ring and using separable generation over
its perfect fraction field makes the evaluation map formally smooth. -/
private theorem mv_field_smooth [CharZero F] [Algebra.EssFiniteType F K]
    [Algebra (MvPolynomial (Fin g) F) K] [IsScalarTower F (MvPolynomial (Fin g) F) K]
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin g) F) K)) :
    Algebra.FormallySmooth (MvPolynomial (Fin g) F) K := by
  letI : FaithfulSMul (MvPolynomial (Fin g) F) K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  letI : Algebra (FractionRing (MvPolynomial (Fin g) F)) K := FractionRing.liftAlgebra (MvPolynomial (Fin g) F) K
  letI : Algebra.EssFiniteType (MvPolynomial (Fin g) F) K := .of_comp F (MvPolynomial (Fin g) F) K
  letI : Algebra.EssFiniteType (FractionRing (MvPolynomial (Fin g) F)) K :=
    .of_comp (MvPolynomial (Fin g) F) (FractionRing (MvPolynomial (Fin g) F)) K
  letI : Algebra.FormallySmooth (MvPolynomial (Fin g) F) (FractionRing (MvPolynomial (Fin g) F)) :=
    .of_isLocalization (nonZeroDivisors (MvPolynomial (Fin g) F))
  exact Algebra.FormallySmooth.comp (MvPolynomial (Fin g) F) (FractionRing (MvPolynomial (Fin g) F)) K

/-- Lift the identity through dual numbers with the specified first-order
displacement of each independent coordinate. -/
theorem independent_derivation [CharZero F] [Algebra.EssFiniteType F K]
    {t : Fin g → K} (ht : AlgebraicIndependent F t) (v : Fin g → K) :
    ∃ D : Derivation F K K, ∀ i, D (t i) = v i := by
  let a : (MvPolynomial (Fin g) F) →ₐ[F] K := aeval t
  let z : Fin g → TrivSqZeroExt K K := fun i => ⟨t i,v i⟩
  let b : (MvPolynomial (Fin g) F) →ₐ[F] TrivSqZeroExt K K := aeval z
  letI : Algebra (MvPolynomial (Fin g) F) K := a.toRingHom.toAlgebra
  letI : IsScalarTower F (MvPolynomial (Fin g) F) K := IsScalarTower.of_algebraMap_eq fun x =>
    (a.commutes x).symm
  letI : Algebra.FormallySmooth (MvPolynomial (Fin g) F) K :=
    mv_field_smooth (F := F) (K := K) (algebraicIndependent_iff_injective_aeval.mp ht)
  letI : Algebra (MvPolynomial (Fin g) F) (TrivSqZeroExt K K) := b.toRingHom.toAlgebra
  have e : (fstHom F K K).comp b = a := by
    ext i
    change (b (X i)).fst = a (X i)
    unfold a b
    rw [aeval_X,aeval_X]
    rfl
  let p : TrivSqZeroExt K K →ₐ[(MvPolynomial (Fin g) F)] K :=
    { (fstHom F K K).toRingHom with
      commutes' := fun q => DFunLike.congr_fun e q }
  have hp : Function.Surjective p := fun x => ⟨⟨x,0⟩,rfl⟩
  have hnil : IsNilpotent (RingHom.ker p.toRingHom) := ⟨2,kerIdeal_sq K K⟩
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (MvPolynomial (Fin g) F) K) p hp hnil
  have hs (x : K) : (s x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id (MvPolynomial (Fin g) F) K) p hp hnil x
  have hab (q : (MvPolynomial (Fin g) F)) : s (a q) = b q := s.commutes q
  have hc (c : F) : s (algebraMap F K c) = algebraMap F (TrivSqZeroExt K K) c := by
    rw [← a.commutes,hab,b.commutes]
  let L : K →ₗ[F] K :=
    { toFun := fun x => (s x).snd
      map_add' := by intro x y; rw [map_add,snd_add]
      map_smul' := by
        intro c x
        change (s (c • x)).snd = c • (s x).snd
        rw [Algebra.smul_def,map_mul,hc,← Algebra.smul_def,snd_smul] }
  have hL (x y : K) : L (x*y) = x • L y + y • L x := by
    change (s (x*y)).snd = x * (s y).snd + y * (s x).snd
    rw [map_mul,snd_mul,hs,hs]
    change x * (s y).snd + (s x).snd * y = _
    rw [mul_comm (s x).snd]
  refine ⟨Derivation.mk' L hL,?_⟩
  intro i
  change (s (t i)).snd = v i
  have h := hab (X i)
  simp only [a,b,aeval_X] at h
  rw [h]
  rfl


end
end Q484.Curve


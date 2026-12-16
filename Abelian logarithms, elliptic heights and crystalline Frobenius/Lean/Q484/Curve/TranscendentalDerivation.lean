import Mathlib

namespace Q484.Curve
open Polynomial TrivSqZeroExt
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {F K R : Type*} [Field F] [Field K] [Algebra F K]

/-- Localizing the polynomial ring and using separable generation over
its perfect fraction field makes the evaluation map formally smooth. -/
private theorem polynomial_field_smooth [CharZero F] [Algebra.EssFiniteType F K]
    [Algebra F[X] K] [IsScalarTower F F[X] K]
    (hinj : Function.Injective (algebraMap F[X] K)) :
    Algebra.FormallySmooth F[X] K := by
  letI : FaithfulSMul F[X] K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  letI : Algebra (FractionRing F[X]) K := FractionRing.liftAlgebra F[X] K
  letI : Algebra.EssFiniteType F[X] K := .of_comp F F[X] K
  letI : Algebra.EssFiniteType (FractionRing F[X]) K :=
    .of_comp F[X] (FractionRing F[X]) K
  letI : Algebra.FormallySmooth F[X] (FractionRing F[X]) :=
    .of_isLocalization (nonZeroDivisors F[X])
  exact Algebra.FormallySmooth.comp F[X] (FractionRing F[X]) K

/-- Lift the identity through dual numbers with the specified first-order
displacement of the transcendental element. -/
theorem transcendental_field_derivation [CharZero F] [Algebra.EssFiniteType F K]
    {t : K} (ht : Transcendental F t) : ∃ D : Derivation F K K, D t = 1 := by
  let a : F[X] →ₐ[F] K := aeval t
  let z : TrivSqZeroExt K K := ⟨t,1⟩
  let b : F[X] →ₐ[F] TrivSqZeroExt K K := aeval z
  letI : Algebra F[X] K := a.toRingHom.toAlgebra
  letI : IsScalarTower F F[X] K := IsScalarTower.of_algebraMap_eq fun x =>
    (a.commutes x).symm
  letI : Algebra.FormallySmooth F[X] K :=
    polynomial_field_smooth (F := F) (K := K) (transcendental_iff_injective.mp ht)
  letI : Algebra F[X] (TrivSqZeroExt K K) := b.toRingHom.toAlgebra
  let p : TrivSqZeroExt K K →ₐ[F[X]] K :=
    { (fstHom F K K).toRingHom with
      commutes' := fun q => (aeval_algHom_apply (fstHom F K K) z q).symm }
  have hp : Function.Surjective p := fun x => ⟨⟨x,0⟩,rfl⟩
  have hnil : IsNilpotent (RingHom.ker p.toRingHom) := ⟨2,kerIdeal_sq K K⟩
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id F[X] K) p hp hnil
  have hs (x : K) : (s x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id F[X] K) p hp hnil x
  have hab (q : F[X]) : s (a q) = b q := s.commutes q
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
  change (s t).snd = 1
  have h := hab X
  simp only [a,b,aeval_X] at h
  rw [h]
  rfl

variable [CommRing R] [IsDomain R] [Algebra F R] [Algebra.FiniteType F R]

theorem clear_derivation_denominators [Algebra R K] [IsFractionRing R K]
    [IsScalarTower F R K] (D : Derivation F K K) {t : R}
    (ht : D (algebraMap R K t) ≠ 0) : ∃ δ : Derivation F R R, δ t ≠ 0 := by
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType F R).out
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) s
    (fun x => D (algebraMap R K x))
  let d : Derivation F K K := algebraMap R K b • D
  have int (x : R) : IsLocalization.IsInteger R (d (algebraMap R K x)) := by
    have hm : x ∈ Algebra.adjoin F (s : Set R) := by rw [hs]; trivial
    induction hm using Algebra.adjoin_induction with
    | mem x hx =>
      change IsLocalization.IsInteger R (algebraMap R K b * D (algebraMap R K x))
      rw [← Algebra.smul_def]
      exact hb x hx
    | algebraMap c =>
      rw [← IsScalarTower.algebraMap_apply F R K,Derivation.map_algebraMap]
      exact IsLocalization.isInteger_zero
    | add x y _ _ hx hy =>
      rw [map_add,map_add]
      exact IsLocalization.isInteger_add hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      exact IsLocalization.isInteger_add (IsLocalization.isInteger_mul ⟨x,rfl⟩ hy)
        (IsLocalization.isInteger_mul ⟨y,rfl⟩ hx)
  have lift (x : R) : ∃ y : R, algebraMap R K y = d (algebraMap R K x) := int x
  choose g hg using lift
  have inj := IsFractionRing.injective R K
  let L : R →ₗ[F] R :=
    { toFun := g
      map_add' := by intro x y; apply inj; rw [hg,map_add,map_add,map_add,hg,hg]
      map_smul' := by
        intro c x
        change g (c • x) = c • g x
        apply inj
        rw [hg,Algebra.smul_def,Algebra.smul_def,map_mul (algebraMap R K),
          map_mul (algebraMap R K),hg,
          ← IsScalarTower.algebraMap_apply F R K,Derivation.leibniz,Derivation.map_algebraMap,
          smul_zero,add_zero,smul_eq_mul] }
  have hL (x y : R) : L (x*y) = x • L y + y • L x := by
    change g (x*y) = x * g y + y * g x
    apply inj
    rw [hg,map_mul,Derivation.leibniz,map_add,map_mul,map_mul,hg,hg,smul_eq_mul,smul_eq_mul]
  refine ⟨Derivation.mk' L hL,?_⟩
  change g t ≠ 0
  intro eq
  have hz := hg t
  rw [eq,map_zero] at hz
  have hb0 : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ inj).mpr (nonZeroDivisors.ne_zero b.property)
  exact mul_ne_zero hb0 ht hz.symm

theorem transcendental_derivation [CharZero F] {t : R} (ht : Transcendental F t) :
    ∃ D : Derivation F R R, D t ≠ 0 := by
  letI : Algebra.EssFiniteType R (FractionRing R) :=
    .of_isLocalization _ (nonZeroDivisors R)
  letI : Algebra.EssFiniteType F (FractionRing R) :=
    .comp F R (FractionRing R)
  let i : R →ₐ[F] FractionRing R := IsScalarTower.toAlgHom F R (FractionRing R)
  have ht' : Transcendental F (i t) := by
    rw [transcendental_iff_injective]
    intro p q h
    rw [aeval_algHom_apply,aeval_algHom_apply] at h
    exact (transcendental_iff_injective.mp ht) (IsFractionRing.injective R (FractionRing R) h)
  obtain ⟨D,hD⟩ := transcendental_field_derivation ht'
  exact clear_derivation_denominators D (t := t) (show D (i t) ≠ 0 by rw [hD]; exact one_ne_zero)

end
end Q484.Curve

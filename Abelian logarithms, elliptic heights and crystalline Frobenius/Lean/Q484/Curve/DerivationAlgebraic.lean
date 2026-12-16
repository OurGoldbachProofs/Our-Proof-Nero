import Mathlib

namespace Q484.Curve
open Polynomial TrivSqZeroExt
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {F K R : Type*} [Field F] [Field K] [Algebra F K]

/-- Localizing the polynomial ring and using separable generation over
its perfect fraction field makes the evaluation map formally smooth. -/
private theorem polynomial_field_smooth_unrestricted [CharZero F]
    [Algebra F[X] K] [IsScalarTower F F[X] K]
    (hinj : Function.Injective (algebraMap F[X] K)) :
    Algebra.FormallySmooth F[X] K := by
  letI : FaithfulSMul F[X] K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  letI : Algebra (FractionRing F[X]) K := FractionRing.liftAlgebra F[X] K

  let _ : Algebra.IsAlgebraic (Algebra.adjoin (FractionRing F[X]) (Set.univ : Set K)) K := by
    constructor
    intro a
    have ha : a ∈ Algebra.adjoin (FractionRing F[X]) (Set.univ : Set K) :=
      Algebra.subset_adjoin (Set.mem_univ _)
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin (FractionRing F[X]) (Set.univ : Set K))
  obtain ⟨s,_,hs⟩ := exists_isTranscendenceBasis_subset (R := FractionRing F[X]) (Set.univ : Set K)
  have : Algebra.IsAlgebraic
      (IntermediateField.adjoin (FractionRing F[X]) (Set.range ((↑) : s → K))) K := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mpr
    apply (isAlgebraic_iff_exists_isTranscendenceBasis_subset (R := FractionRing F[X])
      (s := Set.range ((↑) : s → K))).mpr
    exact ⟨s, fun x hx => ⟨⟨x,hx⟩,rfl⟩, hs⟩
  have : Algebra.FormallySmooth (FractionRing F[X]) K :=
    .of_algebraicIndependent_of_isSeparable hs.1
  letI : Algebra.FormallySmooth F[X] (FractionRing F[X]) :=
    .of_isLocalization (nonZeroDivisors F[X])
  exact Algebra.FormallySmooth.comp F[X] (FractionRing F[X]) K

/-- Lift the identity through dual numbers with the specified first-order
displacement of the transcendental element. -/
theorem transcendental_field_derivation_unrestricted [CharZero F]
    {t : K} (ht : Transcendental F t) : ∃ D : Derivation F K K, D t = 1 := by
  let a : F[X] →ₐ[F] K := aeval t
  let z : TrivSqZeroExt K K := ⟨t,1⟩
  let b : F[X] →ₐ[F] TrivSqZeroExt K K := aeval z
  letI : Algebra F[X] K := a.toRingHom.toAlgebra
  letI : IsScalarTower F F[X] K := IsScalarTower.of_algebraMap_eq fun x =>
    (a.commutes x).symm
  letI : Algebra.FormallySmooth F[X] K :=
    polynomial_field_smooth_unrestricted (F := F) (K := K) (transcendental_iff_injective.mp ht)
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


theorem derivation_algebraic {k L : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [CharZero L] [Algebra k L] (z : L) (h : ∀ D : Derivation k L L, D z = 0) :
    z ∈ Set.range (algebraMap k L) := by
  have hz : IsAlgebraic k z := by
    by_contra ht
    obtain ⟨D,hD⟩ := transcendental_field_derivation_unrestricted (F := k) (t := z) ht
    exact one_ne_zero (hD.symm.trans (h D))
  let E := IntermediateField.adjoin k ({z} : Set L)
  let : Algebra.IsAlgebraic k E := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
  have hm : z ∈ E := IntermediateField.subset_adjoin k _ (Set.mem_singleton z)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic E] at hm
  exact hm

end
end Q484.Curve



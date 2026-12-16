import Mathlib

namespace Q484.Curve

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem stollDerivationBound (R : Type*) [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.EssFiniteType k R] [Algebra R F] [IsFractionRing R F] [IsScalarTower k R F]
    (δ : Derivation k F F) :
    ∃ d : R, d ≠ 0 ∧ ∀ r : R, ∃ y : R, algebraMap R F d * δ (algebraMap R F r) = algebraMap R F y := by
  obtain ⟨s,hs⟩ := (Algebra.essFiniteType_iff k R).mp inferInstance
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) s
    (fun x => δ (algebraMap R F x))
  let D : Derivation k F F := algebraMap R F b • δ
  have integral (x : R) (hx : x ∈ Algebra.adjoin k (s : Set R)) :
      IsLocalization.IsInteger R (D (algebraMap R F x)) := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      change IsLocalization.IsInteger R (algebraMap R F b * δ (algebraMap R F x))
      rw [← Algebra.smul_def]
      exact hb x hx
    | algebraMap c =>
      rw [← IsScalarTower.algebraMap_apply k R F,Derivation.map_algebraMap]
      exact IsLocalization.isInteger_zero
    | add x y _ _ hx hy =>
      rw [map_add,map_add]
      exact IsLocalization.isInteger_add hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      exact IsLocalization.isInteger_add (IsLocalization.isInteger_mul ⟨x,rfl⟩ hy)
        (IsLocalization.isInteger_mul ⟨y,rfl⟩ hx)
  refine ⟨b,nonZeroDivisors.ne_zero b.property,fun r => ?_⟩
  obtain ⟨t,ht,hu,hrt⟩ := hs r
  obtain ⟨a,ha⟩ := integral t ht
  obtain ⟨c,hc⟩ := integral (r*t) hrt
  obtain ⟨u,rfl⟩ := hu
  refine ⟨(↑u⁻¹ : R) * (c - r*a),?_⟩
  change D (algebraMap R F r) = _
  rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hc
  rw [map_mul,map_sub,map_mul,hc,ha,add_sub_cancel_left,← mul_assoc,← map_mul,
    Units.inv_mul,map_one,one_mul]

theorem stollDerivationBoundAtPrime (A R : Type*) [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra.FiniteType k A] [Algebra A R] [Algebra k R] [IsScalarTower k A R]
    [Algebra R F] [IsFractionRing R F] [IsScalarTower k R F]
    (P : Ideal A) [P.IsPrime] [IsLocalization.AtPrime R P] (δ : Derivation k F F) :
    ∃ d : R, d ≠ 0 ∧ ∀ r : R, ∃ y : R, algebraMap R F d * δ (algebraMap R F r) = algebraMap R F y := by
  letI : Algebra.EssFiniteType A R := .of_isLocalization R P.primeCompl
  letI : Algebra.EssFiniteType k R := .comp k A R
  exact stollDerivationBound R δ

end Q484.Curve

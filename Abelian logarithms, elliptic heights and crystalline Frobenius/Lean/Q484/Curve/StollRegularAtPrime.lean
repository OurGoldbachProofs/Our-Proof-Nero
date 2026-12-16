import Mathlib

namespace Q484.Curve

theorem stollRegularAtPrime {k F : Type*} [Field k] [Field F] [Algebra k F]
    (A R : Type*) [CommRing A] [CommRing R] [Algebra A R] [Algebra R F] [Algebra A F]
    [IsScalarTower A R F] (P : Ideal A) [P.IsPrime] [IsLocalization.AtPrime R P]
    (δ : Derivation k F F) (d : A) (hd : IsUnit (algebraMap A R d))
    (h : ∀ r : A, ∃ y : A, algebraMap A F d * δ (algebraMap A F r) = algebraMap A F y) :
    ∀ r : R, ∃ y : R, δ (algebraMap R F r) = algebraMap R F y := by
  have base (r : A) : ∃ y : R, δ (algebraMap R F (algebraMap A R r)) = algebraMap R F y := by
    obtain ⟨y,hy⟩ := h r
    refine ⟨↑hd.unit⁻¹ * algebraMap A R y,?_⟩
    rw [map_mul,← IsScalarTower.algebraMap_apply A R F,← IsScalarTower.algebraMap_apply A R F,
      ← hy,IsScalarTower.algebraMap_apply A R F d,← mul_assoc,← map_mul,hd.val_inv_mul,map_one,one_mul]
  intro r
  obtain ⟨⟨a,s⟩,ha⟩ := IsLocalization.surj P.primeCompl r
  change r * algebraMap A R s.val = algebraMap A R a at ha
  have hs := IsLocalization.map_units R s
  obtain ⟨u,hu⟩ := base s.val
  obtain ⟨v,hv⟩ := base a
  rw [← ha,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hv
  refine ⟨↑hs.unit⁻¹ * (v - r*u),?_⟩
  rw [map_mul,map_sub,map_mul,← hv,← hu,add_sub_cancel_left,← mul_assoc,← map_mul,
    hs.val_inv_mul,map_one,one_mul]

end Q484.Curve

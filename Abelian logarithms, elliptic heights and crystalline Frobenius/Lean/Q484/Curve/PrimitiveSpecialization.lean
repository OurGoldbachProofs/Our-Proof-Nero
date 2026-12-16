import Mathlib

namespace Q484.Curve
open Polynomial
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem clear_polynomial_quotient {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (P Q : R[X])
    (h : P.map (algebraMap R K) ∣ Q.map (algebraMap R K)) :
    ∃ D : R, D ≠ 0 ∧ P ∣ C D * Q := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨D,hD,hd⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) q
  refine ⟨D,nonZeroDivisors.ne_zero hD,IsLocalization.integerNormalization (nonZeroDivisors R) q,?_⟩
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  rw [Polynomial.map_mul,map_C,Polynomial.map_mul,hd,hq,
    ← IsScalarTower.algebraMap_smul K D q,← C_mul']
  ring

theorem primitive_specialization {F L ι : Type*} [Field F] [Field L] [Algebra F L]
    (x : ι → L) (hx : AlgebraicIndependent F x) (b : L) (P Q : (MvPolynomial ι F)[X]) :
    let K := IntermediateField.adjoin F (Set.range x)
    let u : ι → K := fun i => ⟨x i,IntermediateField.subset_adjoin F _ ⟨i,rfl⟩⟩
    ∀ c : K, c ≠ 0 → P.map (MvPolynomial.aeval u).toRingHom = C c * minpoly K b →
      Q.eval₂ (MvPolynomial.aeval x).toRingHom b = 0 →
      ∃ D : MvPolynomial ι F, MvPolynomial.aeval x D ≠ 0 ∧ P ∣ C D * Q := by
  intro K u c hc hp hq
  let φ : MvPolynomial ι F →+* K := (MvPolynomial.aeval u).toRingHom
  have comp : (K.val.comp (MvPolynomial.aeval u)) = MvPolynomial.aeval x := by
    ext i
    simp [u]
  have hcomp : (algebraMap K L).comp φ = (MvPolynomial.aeval x).toRingHom :=
    congrArg AlgHom.toRingHom comp
  have hz : aeval b (Q.map φ) = 0 := by
    rw [aeval_def,eval₂_map,hcomp,hq]
  obtain ⟨q,he⟩ := minpoly.dvd K b hz
  have hd : P.map φ ∣ Q.map φ := by
    refine ⟨C c⁻¹ * q,?_⟩
    change Q.map φ = P.map (MvPolynomial.aeval u).toRingHom * _
    rw [hp,he,mul_mul_mul_comm,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  have heval : hx.reprField.toRingHom.comp φ =
      algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) := by
    apply RingHom.ext
    intro a
    apply hx.aevalEquivField.injective
    change hx.aevalEquivField (hx.aevalEquivField.symm (φ a)) = _
    rw [AlgEquiv.apply_symm_apply]
    apply Subtype.ext
    exact (DFunLike.congr_fun comp a).trans (hx.aevalEquivField_algebraMap_apply_coe a).symm
  have hh := map_dvd (Polynomial.mapRingHom hx.reprField.toRingHom) hd
  rw [coe_mapRingHom,Polynomial.map_map,Polynomial.map_map,heval] at hh
  obtain ⟨D,hD,hdiv⟩ := clear_polynomial_quotient P Q hh
  exact ⟨D,(map_ne_zero_iff _ (algebraicIndependent_iff_injective_aeval.2 hx)).mpr hD,hdiv⟩

end Q484.Curve

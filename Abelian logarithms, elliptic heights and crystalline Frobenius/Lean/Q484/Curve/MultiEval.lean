import Mathlib

namespace Q484.Curve
open Polynomial
variable (F : Type) [Field F] {L : Type} [NontriviallyNormedField L]
  [Algebra F L] {ι : Type} [Fintype ι] (g : (ι → L) → L)

noncomputable def multi_eval (z : ι → L) : (MvPolynomial ι F)[X] →ₐ[F] L :=
  { eval₂RingHom (MvPolynomial.aeval (R := F) z).toRingHom (g z) with
    commutes' := by
      intro a
      rw [IsScalarTower.algebraMap_apply F (MvPolynomial ι F) (MvPolynomial ι F)[X]]
      change eval₂ (MvPolynomial.aeval (R := F) z).toRingHom (g z)
        (C (algebraMap F (MvPolynomial ι F) a)) = _
      rw [eval₂_C]
      exact (MvPolynomial.aeval (R := F) z).commutes a }

theorem multi_eval_apply (z : ι → L) (Q : (MvPolynomial ι F)[X]) :
    multi_eval F g z Q = Q.eval₂ (MvPolynomial.aeval z).toRingHom (g z) := rfl

theorem multi_eval_continuous (x : ι → L) (hg : ContinuousAt g x) (Q : (MvPolynomial ι F)[X]) :
    ContinuousAt (fun z => multi_eval F g z Q) x := by
  have h (a : MvPolynomial ι F) : Continuous (fun z : ι → L => MvPolynomial.aeval z a) := by
    induction a using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.aeval_C]
      exact continuous_const
    | add a b ha hb =>
      simp only [map_add]
      exact ha.add hb
    | mul_X a i ha =>
      simp only [map_mul,MvPolynomial.aeval_X]
      exact ha.mul (continuous_apply i)
  induction Q using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    simp only [multi_eval_apply, eval₂_C, eval₂_X]
    exact (h a).continuousAt.mul (hg.pow n)

end Q484.Curve

import Q484.Signed.CMMarkShearComplex
import Q484.Signed.CMMarkShearPolyMass

namespace Q484.Signed
open Q484.Crystal Q484.HeightGrid Q484.Criterion Q484.Smooth Polynomial
variable {F I T : Type} [Field F] [CharZero F] {d L : ℕ}

private theorem massMul {p q : Polynomial (MvPolynomial (Fin d) ℂ)} {a b : ℝ}
    (hp : cmShearPolyMass p ≤ a) (hq : cmShearPolyMass q ≤ b) :
    cmShearPolyMass (p*q) ≤ a*b :=
  (cmShearPolyMass_mul _ _).trans (mul_le_mul hp hq (cmShearPolyMass_nonneg _)
    ((cmShearPolyMass_nonneg _).trans hp))

private theorem massAdd {p q : Polynomial (MvPolynomial (Fin d) ℂ)} {a b : ℝ}
    (hp : cmShearPolyMass p ≤ a) (hq : cmShearPolyMass q ≤ b) :
    cmShearPolyMass (p+q) ≤ a+b :=
  (cmShearPolyMass_add _ _).trans (add_le_add hp hq)

private theorem massSub {p q : Polynomial (MvPolynomial (Fin d) ℂ)} {a b : ℝ}
    (hp : cmShearPolyMass p ≤ a) (hq : cmShearPolyMass q ≤ b) :
    cmShearPolyMass (p-q) ≤ a+b :=
  (cmShearPolyMass_sub _ _).trans (add_le_add hp hq)

theorem cm_shear_complex_mass (e : Col I T ≃ Fin d) (i j : T → I) (n : ℕ)
    (x : MarkParam I T → Fin L) (hL : 1 ≤ (L : ℝ)) (u : Fin d) :
    cmShearPolyMass (cmShearComplex e i j n x u) ≤ (3 + 6*(n:ℝ)) * (L:ℝ)^2 := by
  have hv (a : Fin d) : cmShearPolyMass (C (MvPolynomial.X a : MvPolynomial (Fin d) ℂ)) ≤ 1 :=
    (cmShearPolyMass_C _).trans (simplexMass_X _)
  have hn : cmShearPolyMass (C (MvPolynomial.C (n:ℂ) : MvPolynomial (Fin d) ℂ)) ≤ (n:ℝ) := by
    exact (cmShearPolyMass_C _).trans ((simplexMass_C _).trans (Complex.norm_natCast n).le)
  have hx (a : Fin L) :
      cmShearPolyMass (C (MvPolynomial.C (gridNode ℂ a) : MvPolynomial (Fin d) ℂ)) ≤ (L:ℝ) := by
    refine (cmShearPolyMass_C _).trans ((simplexMass_C _).trans ?_)
    rw [gridNode, Complex.norm_natCast]
    exact_mod_cast a.isLt.le
  have hsq : (L:ℝ) ≤ (L:ℝ)^2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) n)
  have hbase : 1 ≤ (3 + 6*(n:ℝ)) * (L:ℝ)^2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (L:ℝ))]
  unfold cmShearComplex cmShearFin
  cases e.symm u <;> simp only [cmShearPolynomial, cmTranslationShear, cmCentralShear,
    Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_one, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.rename_X, MvPolynomial.rename_C]
  · exact (hv _).trans hbase
  · refine (massAdd (hv _) (massMul (massMul (massMul
      (massSub cmShearPolyMass_X cmShearPolyMass_one) hn) (hx _)) (hv _))).trans ?_
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (L:ℝ))]
  · refine (massAdd (massAdd (hv _) (massMul (massMul
      (massSub cmShearPolyMass_one cmShearPolyMass_X) (hx _)) (hv _)))
      (massMul (massMul (massMul (massSub cmShearPolyMass_X cmShearPolyMass_one) hn)
        (massSub (massAdd (hx _) (massMul (hx _) (hx _)))
          (massMul (massMul cmShearPolyMass_X (hx _)) (hx _)))) (hv _))).trans ?_
    nlinarith
  · exact (hv _).trans hbase
  · exact (hv _).trans hbase

theorem cm_shear_complex_bound (σ : F →ₐ[ℚ] ℂ)
    (e : Col I T ≃ Fin d) (i j : T → I) (n : ℕ) (x : MarkParam I T → Fin L)
    (t u : Fin d → ℕ) (k : ℕ) {J : ℕ} (hL : 1 ≤ (L:ℝ)) (ht : ∑ a, t a ≤ J) :
    ‖σ (MvPolynomial.eval (fun v => gridNode F (x v))
      (cmShearCoeff (cmShearCoordinates F e i j n) t u k))‖ ≤
      ((3 + 6*(n:ℝ)) * (L:ℝ)^2)^J := by
  rw [cm_shear_coeff_complex]
  exact cm_shear_coeff_mass _ t u k
    (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (one_le_pow₀ hL)) (cm_shear_complex_mass e i j n x hL) ht

end Q484.Signed


import Mathlib

namespace Q484.Signed

variable {R : Type*} [CommRing R] {I : Ideal R} [IsAdicComplete I R]
    {f : Polynomial R} (hf : f.IsDistinguishedAt I)

/-- Weierstrass division identifies the power series quotient with
the algebra obtained by adjoining the root of the distinguished polynomial. -/
noncomputable def powerQuotientEquiv :
    (PowerSeries R ⧸ Ideal.span {(f : PowerSeries R)}) ≃ₐ[R] AdjoinRoot f :=
  hf.algEquivQuotient.symm

theorem powerQuotientEquiv_mk (g : Polynomial R) :
    powerQuotientEquiv hf (Ideal.Quotient.mk _ (g : PowerSeries R)) = AdjoinRoot.mk f g := by
  change hf.algEquivQuotient.symm (Ideal.Quotient.mk _ (g : PowerSeries R)) =
    Ideal.Quotient.mk (Ideal.span {f}) g
  apply hf.algEquivQuotient.injective
  rw [AlgEquiv.apply_symm_apply]
  change _ = Ideal.Quotient.mk _ (Polynomial.coeToPowerSeries.algHom R g)
  simp

theorem powerQuotientEquiv_X :
    powerQuotientEquiv hf (Ideal.Quotient.mk _ PowerSeries.X) = AdjoinRoot.root f := by
  rw [← Polynomial.coe_X, powerQuotientEquiv_mk]
  rfl

theorem powerQuotientEquiv_X_mul (x : PowerSeries R ⧸ Ideal.span {(f : PowerSeries R)}) :
    powerQuotientEquiv hf (Ideal.Quotient.mk _ PowerSeries.X * x) =
      AdjoinRoot.root f * powerQuotientEquiv hf x := by
  rw [map_mul, powerQuotientEquiv_X]

theorem padic_power_quotient {p : ℕ} [Fact p.Prime] {g : Polynomial ℤ_[p]}
    (hg : g.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) :
    ∃ e : (PowerSeries ℤ_[p] ⧸ Ideal.span {(g : PowerSeries ℤ_[p])}) ≃ₗ[ℤ_[p]] AdjoinRoot g,
      ∀ x, e (Ideal.Quotient.mk _ PowerSeries.X * x) = AdjoinRoot.root g * e x :=
  ⟨(powerQuotientEquiv hg).toLinearEquiv, powerQuotientEquiv_X_mul hg⟩

end Q484.Signed

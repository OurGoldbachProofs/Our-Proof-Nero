import Q484.Signed.PresentationCons
import Q484.Signed.ProductBaseChange
import Q484.Signed.PowerRational

namespace Q484.Signed
open scoped TensorProduct

set_option maxHeartbeats 1800000 in
theorem integralPresentation_distinguished {p : ℕ} [Fact p.Prime] {M V : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup V] [Module ℤ_[p] V]
    {I : Ideal ℤ_[p]} [IsAdicComplete I ℤ_[p]]
    {f : Polynomial ℤ_[p]} (hf : f.IsDistinguishedAt I)
    (E : Module.End ℤ_[p] M) (R : Module.End ℤ_[p] V)
    (e : M ≃ₗ[ℤ_[p]] (PowerSeries ℤ_[p] ⧸ Ideal.span {(f : PowerSeries ℤ_[p])}) × V)
    (he : ∀ x, e (E x) = (Ideal.Quotient.mk _ PowerSeries.X * (e x).1, R (e x).2))
    {ξ : PowerSeries ℤ_[p]} (tail : IntegralPresentation (R.baseChange ℚ_[p]) ξ) :
    IntegralPresentation (E.baseChange ℚ_[p]) ((f : PowerSeries ℤ_[p]) * ξ) := by
  let U := PowerSeries ℤ_[p] ⧸ Ideal.span {(f : PowerSeries ℤ_[p])}
  let T : Module.End ℤ_[p] U := LinearMap.mul ℤ_[p] U (Ideal.Quotient.mk (Ideal.span {(f : PowerSeries ℤ_[p])}) PowerSeries.X)
  obtain ⟨d, hd⟩ := product_baseChange p E T R e he
  refine integralPresentation_cons f hf.monic (E.baseChange ℚ_[p]) (R.baseChange ℚ_[p])
    (d.trans ((powerRationalEquiv ℚ_[p] hf).prodCongr (LinearEquiv.refl _ _))) ?_ tail
  intro x
  change (powerRationalEquiv ℚ_[p] hf (d ((E.baseChange ℚ_[p]) x)).1,
    (d ((E.baseChange ℚ_[p]) x)).2) =
      (AdjoinRoot.root _ * powerRationalEquiv ℚ_[p] hf (d x).1, (R.baseChange ℚ_[p]) (d x).2)
  rw [hd]
  exact Prod.ext (powerRationalEquiv_X_mul ℚ_[p] hf (d x).1) rfl

end Q484.Signed

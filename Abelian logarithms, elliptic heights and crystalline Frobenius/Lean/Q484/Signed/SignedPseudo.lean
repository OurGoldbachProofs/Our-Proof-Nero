import Q484.Signed.PseudoIso
import Q484.Signed.PresentationTransfer
import Q484.Signed.SelmerIntegral

namespace Q484.Signed

/-- A pseudo-isomorphism to the elementary module identifies the integral
generator used in Poitou–Tate with the generator on the actual dual. -/
noncomputable def SignedCharacteristic.ofPseudo {p : ℕ} [Fact p.Prime] {M D : Type*}
    [AddCommGroup M] [AddCommGroup D] [Module ℤ_[p] M] [Module ℤ_[p] D]
    [Module (PowerSeries ℤ_[p]) M] [Module (PowerSeries ℤ_[p]) D]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) M] [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) D]
    (f : M →ₗ[PowerSeries ℤ_[p]] D)
    (hk : Finite (LinearMap.ker f)) (hc : Finite (D ⧸ LinearMap.range f))
    (E : Module.End ℤ_[p] M) (hE : ∀ x, E x = (PowerSeries.X : PowerSeries ℤ_[p]) • x)
    (data : SignedCharacteristic p D) : SignedCharacteristic p M where
  ξ := data.ξ
  E := E
  actionX := hE
  presentation := by
    let g := f.restrictScalars ℤ_[p]
    have h : g.comp E = data.E.comp g := by
      ext x
      change f (E x) = data.E (f x)
      rw [hE, data.actionX, map_smul]
    exact integralPresentation_transfer (E.baseChange ℚ_[p]) (data.E.baseChange ℚ_[p])
      (pseudoIsoEquiv p g hk hc) (pseudoIsoIntertwine p g hk hc E data.E h) data.presentation

end Q484.Signed

import Q484.Signed.SelmerIntegral

namespace Q484.Signed

/-- The representative chosen for the integral characteristic ideal in
reciprocity may differ from the elementary product by a Λ-unit. -/
def SignedCharacteristic.replace {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] [Module (PowerSeries ℤ_[p]) M]
    (data : SignedCharacteristic p M) (ξ : PowerSeries ℤ_[p]) (h : Associated ξ data.ξ) :
    SignedCharacteristic p M where
  ξ := ξ
  E := data.E
  actionX := data.actionX
  presentation := by
    obtain ⟨ι, fi, de, b, g, μ, hb, hξ⟩ := data.presentation
    exact ⟨ι, fi, de, b, g, μ, hb, h.trans hξ⟩

end Q484.Signed

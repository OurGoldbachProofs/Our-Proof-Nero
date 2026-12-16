import Q484.Signed.SelmerContinuousInputs
import Q484.Signed.SelmerStrictFinite

namespace Q484.Signed

theorem continuousSelmerPairing {T : Type*} [AddCommGroup T] (p : ℕ) [Fact p.Prime]
    (B : AddSubgroup T) [Module (PowerSeries ℤ_[p]) (KummerChar B)]
    (e : T ≃+ T) (σ : B ≃+ B) (compat : ∀ b : B, (σ b).val = e b.val)
    (hb : continuousDualAction p B e) :
    ∀ (χ : KummerChar B) b,
      ((PowerSeries.X : PowerSeries ℤ_[p]) • χ) (σ b) + χ (σ b) = χ b :=
  fun χ b => hb.2 χ b (σ b) (compat b)

end Q484.Signed

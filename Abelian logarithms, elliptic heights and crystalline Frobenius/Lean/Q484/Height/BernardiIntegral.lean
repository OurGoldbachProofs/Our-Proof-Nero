import Q484.Height.BernardiCurve
import Q484.Height.BernardiTransport
import Q484.Height.BernardiSquare
import Q484.Height.BernardiIntModel

namespace Q484.Height
open PowerSeries Q484.Signed WeierstrassCurve.Affine

/-- On the simultaneous smooth subgroup the positive square root of
the denominator is intrinsic.  The classical coordinate is x+b₂/12. -/
theorem bernardi_integral {K G : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
    [AddCommGroup G] [Module.IsTorsionFree ℤ G]
    (W : WeierstrassCurve.Affine ℤ) (f : G →+ (W.map (Int.castRingHom ℚ)).Point)
    (hf : Function.Injective f) (x y : G → ℚ)
    (hxy : ∀ A, A ≠ 0 → ∃ h : (W.map (Int.castRingHom ℚ)).Nonsingular (x A) (y A),
      f A = Point.some _ _ h)
    (smooth : BernardiIntSmooth W x y)
    (L : K → K) (mulL : ∀ a b, a ≠ 0 → b ≠ 0 → L (a*b) = L a + L b)
    (z : G →+ K) (σ h : G → K) (P : PowerSeries K) (even : sigmaEven P)
    (hz : ∀ A, A ≠ 0 → z A ≠ 0) (hs : ∀ A, A ≠ 0 → σ A ≠ 0)
    (values : ∀ A, A ≠ 0 → SeriesValue (z A) (bernardiSeries P) (σ A))
    (coords : ∀ A, A ≠ 0 → SeriesValue (z A) (1+X^2*P) ((z A)^2*(x A : K)))
    {F : Type*} [Field F] (ι : K →+* F)
    (fw : ∀ a b : F, ReciprocalFactor
      (PowerSeries.map ι (bernardiSeries (P+C ((W.b₂ : K)/12)))) a b)
    (hh : ∀ A, A ≠ 0 → h A = 2 * L (((Nat.sqrt (x A).den : ℚ) : K) / σ A))
    (h0 : h 0 = 0) : ∀ A B, h (A+B) + h (A-B) = 2*h A + 2*h B := by
  have denom (A : G) (ha : A ≠ 0) :
      0 < Nat.sqrt (x A).den ∧ (x A).den = (Nat.sqrt (x A).den)^2 := by
    obtain ⟨a,_⟩ := hxy A ha
    obtain ⟨d,hd,ed⟩ := bernardi_square W a.1
    rw [ed, pow_two d, Nat.sqrt_eq, pow_two d]
    exact ⟨hd,rfl⟩
  exact bernardi_curve _ f hf x y hxy (bernardiIntModel W x y smooth)
    (fun A => Nat.sqrt (x A).den) (fun A ha => (denom A ha).1) (fun A ha => (denom A ha).2)
    L mulL z σ h P even hz hs values coords (bernardi_transport even _ ι fw) hh h0

end Q484.Height

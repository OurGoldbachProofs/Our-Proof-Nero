import Q484.Height.BernardiIntegral
import Q484.Height.BernardiGood

namespace Q484.Height
open PowerSeries Q484.Signed WeierstrassCurve.Affine

local instance bernardiRegularPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

noncomputable def bernardiHeight {G K : Type*} [AddCommGroup G] [Field K] [CharZero K]
    (L : K → K) (x : G → ℚ) (σ : G → K) (A : G) : K := by
  classical
  exact if A = 0 then 0 else 2 * L (((Nat.sqrt (x A).den : ℚ) : K) / σ A)

/-- At bad primes it suffices to be in the origin disk. No ordinary
or semistable reduction condition is imposed at the evaluation place. -/
theorem bernardi_regular {K G : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
    [AddCommGroup G] [Module.IsTorsionFree ℤ G]
    (W : WeierstrassCurve.Affine ℤ) (f : G →+ (W.map (Int.castRingHom ℚ)).Point)
    (hf : Function.Injective f) (x y : G → ℚ)
    (hxy : ∀ A, A ≠ 0 → ∃ h : (W.map (Int.castRingHom ℚ)).Nonsingular (x A) (y A),
      f A = Point.some _ _ h)
    (bad : Set Nat.Primes)
    (good : ∀ p : Nat.Primes, p ∉ bad → (W.map (Int.castRingHom (ZMod p.val))).IsElliptic)
    (pole : ∀ p : Nat.Primes, p ∈ bad → ∀ A, A ≠ 0 → bernardiVal p.val (x A) < 0)
    (L : K → K) (mulL : ∀ a b, a ≠ 0 → b ≠ 0 → L (a*b) = L a + L b)
    (z : G →+ K) (σ : G → K) (P : PowerSeries K) (even : sigmaEven P)
    (hz : ∀ A, A ≠ 0 → z A ≠ 0) (hs : ∀ A, A ≠ 0 → σ A ≠ 0)
    (values : ∀ A, A ≠ 0 → SeriesValue (z A) (bernardiSeries P) (σ A))
    (coords : ∀ A, A ≠ 0 → SeriesValue (z A) (1+X^2*P) ((z A)^2*(x A : K)))
    {F : Type*} [Field F] (ι : K →+* F)
    (fw : ∀ a b : F, ReciprocalFactor
      (PowerSeries.map ι (bernardiSeries (P+C ((W.b₂ : K)/12)))) a b) :
    ∀ A B, bernardiHeight L x σ (A+B) + bernardiHeight L x σ (A-B) =
      2*bernardiHeight L x σ A + 2*bernardiHeight L x σ B := by
  have eq (A : G) (ha : A ≠ 0) : (W.map (Int.castRingHom ℚ)).Equation (x A) (y A) := by
    obtain ⟨h,_⟩ := hxy A ha
    exact h.1
  exact bernardi_integral W f hf x y hxy (bernardi_good W x y bad eq good pole)
    L mulL z σ (bernardiHeight L x σ) P even hz hs values coords ι fw
    (fun A ha => by simp [bernardiHeight,ha]) (by simp [bernardiHeight])

end Q484.Height

import Q484.Height.BernardiDiagonal
import Q484.Height.BernardiTaylor
import Q484.Signed.SigmaBernardiEven

namespace Q484.Height
open PowerSeries Q484.Signed

variable {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]

/-- The Taylor form of the reciprocal factor after Fan–Wan (8.2)
is used in the formal ring only. -/
def ReciprocalFactor {F : Type*} [CommRing F] (σ : PowerSeries F) (u v : F) : Prop :=
  bernardiTaylor σ 0 * C (rescale (u+v) σ) * bernardiTaylor σ (v-u) =
    bernardiTaylor σ v * C (rescale u (derivative σ)) * bernardiTaylor σ (-u) * C (rescale v σ) +
    bernardiTaylor σ v * C (rescale u σ) * derivative (bernardiTaylor σ (-u)) * C (rescale v σ) +
    bernardiTaylor σ v * C (rescale u σ) * bernardiTaylor σ (-u) * C (rescale v (derivative σ)) -
    derivative (bernardiTaylor σ v) * C (rescale u σ) * bernardiTaylor σ (-u) * C (rescale v σ)

theorem bernardi_series_add {u v a b x y plus minus : K} {P : PowerSeries K}
    (even : sigmaEven P)
    (hu : u ≠ 0) (hv : v ≠ 0) (na : a ≠ 0) (nb : b ≠ 0)
    (ha : SeriesValue u (bernardiSeries P) a) (hb : SeriesValue v (bernardiSeries P) b)
    (hp : SeriesValue (u+v) (bernardiSeries P) plus)
    (hm : SeriesValue (u-v) (bernardiSeries P) minus)
    (hx : SeriesValue u (1 + X^2*P) (u^2*x)) (hy : SeriesValue v (1 + X^2*P) (v^2*y))
    (fw : ReciprocalFactor (bernardiSeries P) u v) :
    plus * minus / (a^2 * b^2) = y - x := by
  obtain ⟨g,hg,eg,cg⟩ := bernardi_series_factor even
  have odd : ∀ n : ℕ, Even n → coeff n (bernardiSeries P) = 0 := by
    intro n hn
    rw [hg]
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_X_mul]
      apply eg
      obtain ⟨k,hk⟩ := hn
      exact ⟨k-1,by omega⟩
  have norm : coeff 1 (bernardiSeries P) = 1 := by
    rw [hg,show 1 = Nat.succ 0 from rfl,coeff_succ_X_mul,coeff_zero_eq_constantCoeff,cg]
  exact bernardi_diagonal (offset := 0) hu hv na nb ha hb hp hm
    (by simpa using hx) (by simpa using hy) (bernardi_series_curvature P)
    (bernardiTaylor_fw _ u v odd norm fw)

end Q484.Height

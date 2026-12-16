import Q484.Height.BernardiSeriesAdd
import Q484.Height.BernardiLocal

namespace Q484.Height
open PowerSeries Q484.Signed

/-- Bernardi quadraticity on the subgroup of simultaneous local definition.
The ordinate and sigma series are evaluated only on the original disc.
The formal reciprocal identity is used after clearing denominators. -/
theorem bernardi_subgroup {K G : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
    [AddCommGroup G] [Module.IsTorsionFree ℤ G]
    (L : K → K) (mulL : ∀ a b, a ≠ 0 → b ≠ 0 → L (a*b) = L a + L b)
    (z : G →+ K) (x d : G → ℚ) (σ h : G → K)
    (P : PowerSeries K) (even : sigmaEven P)
    (hz : ∀ A, A ≠ 0 → z A ≠ 0) (hd : ∀ A, A ≠ 0 → d A ≠ 0)
    (hs : ∀ A, A ≠ 0 → σ A ≠ 0)
    (values : ∀ A, A ≠ 0 → SeriesValue (z A) (bernardiSeries P) (σ A))
    (coords : ∀ A, A ≠ 0 → SeriesValue (z A) (1+X^2*P) ((z A)^2*(x A : K)))
    (fw : ∀ u v : K, ReciprocalFactor (bernardiSeries P) u v)
    (hh : ∀ A, A ≠ 0 → h A = 2 * L ((d A : K) / σ A))
    (h0 : h 0 = 0) (he : ∀ A, h (-A) = h A)
    (order : ∀ A B, A ≠ 0 → B ≠ 0 → A ≠ B → A ≠ -B →
      ∀ p : ℕ, p.Prime → padicValRat p (x B - x A) =
        padicValRat p (d (A+B)) + padicValRat p (d (A-B)) -
          (2 * padicValRat p (d A) + 2 * padicValRat p (d B))) :
    ∀ A B, h (A+B) + h (A-B) = 2*h A + 2*h B := by
  refine bernardi_local_quadratic L mulL d x σ h hd hs hh h0 he order ?_
  intro A B ha hb hab hn
  have hp := values (A+B) (fun e => hn (eq_neg_of_add_eq_zero_left e))
  have hm := values (A-B) (sub_ne_zero.mpr hab)
  rw [map_add] at hp
  rw [map_sub] at hm
  exact bernardi_series_add even (hz A ha) (hz B hb) (hs A ha) (hs B hb)
    (values A ha) (values B hb) hp hm (coords A ha) (coords B hb) (fw _ _)

end Q484.Height

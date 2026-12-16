import Q484.Height.BernardiSubgroup
import Q484.Height.BernardiModel
import Q484.Height.BernardiPointAdd
import Q484.Height.BernardiPointNeg
import Q484.Height.BernardiOddValue

namespace Q484.Height
open PowerSeries Q484.Signed WeierstrassCurve.Affine

/-- Quadraticity on a torsion-free subgroup of the smooth locus, evaluated
in a common logarithm chart of the rational Weierstrass curve. -/
theorem bernardi_curve {K G : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
    [AddCommGroup G] [Module.IsTorsionFree ℤ G]
    (W : WeierstrassCurve.Affine ℚ) (f : G →+ W.Point) (hf : Function.Injective f)
    (x y : G → ℚ) (hxy : ∀ A, A ≠ 0 → ∃ h : W.Nonsingular (x A) (y A), f A = Point.some _ _ h)
    (M : BernardiModel W x y)
    (d : G → ℕ) (hd : ∀ A, A ≠ 0 → 0 < d A) (den : ∀ A, A ≠ 0 → (x A).den = (d A)^2)
    (L : K → K) (mulL : ∀ a b, a ≠ 0 → b ≠ 0 → L (a*b) = L a + L b)
    (z : G →+ K) (σ h : G → K) (P : PowerSeries K) (even : sigmaEven P)
    (hz : ∀ A, A ≠ 0 → z A ≠ 0) (hs : ∀ A, A ≠ 0 → σ A ≠ 0)
    (values : ∀ A, A ≠ 0 → SeriesValue (z A) (bernardiSeries P) (σ A))
    (coords : ∀ A, A ≠ 0 → SeriesValue (z A) (1+X^2*P) ((z A)^2*(x A : K)))
    (addition : ∀ u v : K, rescale (u+v) (bernardiSeries P) * rescale (u-v) (bernardiSeries P) =
      (rescale v (bernardiSeries P))^2 * rescale u (sigmaCurv (bernardiSeries P)) -
      (rescale u (bernardiSeries P))^2 * rescale v (sigmaCurv (bernardiSeries P)))
    (hh : ∀ A, A ≠ 0 → h A = 2 * L (((d A : ℚ) : K) / σ A))
    (h0 : h 0 = 0) : ∀ A B, h (A+B) + h (A-B) = 2*h A + 2*h B := by
  have odd := bernardi_odd_value z σ P even values
  have he := bernardi_point_even W f x y hxy d den L mulL σ h odd hh h0
  refine bernardi_local_quadratic L mulL (fun A => (d A : ℚ)) x σ h
    (fun A ha => by exact_mod_cast (hd A ha).ne') hs hh h0 he ?_ ?_
  · intro A B ha hb hab hn
    obtain ⟨hne,hp,hm⟩ := bernardi_point_add W f hf x y hxy ha hb hab hn
    obtain ⟨a,_⟩ := hxy A ha
    obtain ⟨b,_⟩ := hxy B hb
    exact M.order d hd den A B ha hb hab hn a.1 b.1 hne hp hm
  · intro A B ha hb hab hn
    have hp := values (A+B) (fun e => hn (eq_neg_of_add_eq_zero_left e))
    have hm := values (A-B) (sub_ne_zero.mpr hab)
    rw [map_add] at hp
    rw [map_sub] at hm
    exact bernardi_diagonal (offset := 0) (hz A ha) (hz B hb) (hs A ha) (hs B hb)
      (values A ha) (values B hb) hp hm (by simpa using coords A ha)
      (by simpa using coords B hb) (bernardi_series_curvature P) (addition _ _)

end Q484.Height

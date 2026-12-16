import Q484.Height.Bernardi
import Q484.Height.BernardiRatio

namespace Q484.Height

variable {G K : Type*} [AddCommGroup G] [Module.IsTorsionFree ℤ G] [Field K] [CharZero K]

/-- At a bad prime the local input is a valuation of the difference of
x-coordinates. The sigma identity is required only on the given subgroup. -/
theorem bernardi_local_quadratic (L : K → K)
    (mulL : ∀ a b, a ≠ 0 → b ≠ 0 → L (a*b) = L a + L b)
    (d X : G → ℚ) (σ h : G → K)
    (hd : ∀ x, x ≠ 0 → d x ≠ 0) (hs : ∀ x, x ≠ 0 → σ x ≠ 0)
    (hh : ∀ x, x ≠ 0 → h x = 2 * L ((d x : K) / σ x))
    (h0 : h 0 = 0) (he : ∀ x, h (-x) = h x)
    (localOrder : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y →
      ∀ p : ℕ, p.Prime → padicValRat p (X y - X x) =
        padicValRat p (d (x+y)) + padicValRat p (d (x-y)) -
          (2 * padicValRat p (d x) + 2 * padicValRat p (d y)))
    (addition : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y →
      σ (x+y)*σ (x-y)/(σ x^2*σ y^2) = (X y : K) - (X x : K)) :
    ∀ x y, h (x+y) + h (x-y) = 2*h x + 2*h y := by
  refine bernardi_quadratic L mulL (fun x => (d x : K)) σ h
    (fun x hx => by exact_mod_cast hd x hx) hs hh h0 he ?_
  intro x y hx hy hxy hn
  have hp : x + y ≠ 0 := fun e => hn (eq_neg_of_add_eq_zero_left e)
  have hm := sub_ne_zero.mpr hxy
  have ha := addition x y hx hy hxy hn
  rw [← Rat.cast_sub] at ha
  have ne : X y - X x ≠ 0 := by
    intro e
    rw [e,Rat.cast_zero] at ha
    exact (div_ne_zero (mul_ne_zero (hs _ hp) (hs _ hm))
      (mul_ne_zero (pow_ne_zero 2 (hs _ hx)) (pow_ne_zero 2 (hs _ hy)))) ha
  exact bernardi_ratio _ _ _ _ _ _ (hd _ hp) (hd _ hm) (hd _ hx) (hd _ hy) ne
    (localOrder x y hx hy hxy hn) ha

end Q484.Height

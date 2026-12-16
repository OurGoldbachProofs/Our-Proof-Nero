import Q484.Height.Quadratic

namespace Q484.Height

variable {G K : Type*} [AddCommGroup G] [Field K] [CharZero K]
variable (L : K → K) (mulL : ∀ a b, a ≠ 0 → b ≠ 0 → L (a*b) = L a + L b)

include mulL in
private theorem bernDiv (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    L (a/b) = L a - L b := by
  have h := mulL (a/b) b (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ _ hb] at h
  exact eq_sub_of_add_eq h.symm

include mulL in
private theorem bernRatio (a b c d : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    L (a*b/(c^2*d^2)) = L a + L b - (2*L c + 2*L d) := by
  rw [bernDiv L mulL _ _ (mul_ne_zero ha hb)
    (mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hd)),
    mulL _ _ ha hb, mulL _ _ (pow_ne_zero 2 hc) (pow_ne_zero 2 hd),
    pow_two, pow_two, mulL _ _ hc hc, mulL _ _ hd hd]
  ring

/- Lines 2319–2350. The two input ratios are the signed denominator
and Bernardi sigma addition identities. The sign covers either order
of the rational x-coordinates. -/
include mulL in
theorem bernardi_quadratic [Module.IsTorsionFree ℤ G] (d σ h : G → K)
    (hd : ∀ x, x ≠ 0 → d x ≠ 0) (hs : ∀ x, x ≠ 0 → σ x ≠ 0)
    (hh : ∀ x, x ≠ 0 → h x = 2 * L (d x / σ x))
    (h0 : h 0 = 0) (he : ∀ x, h (-x) = h x)
    (ratio : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y →
      ∃ ε : K, ε^2 = 1 ∧
        d (x+y)*d (x-y)/(d x^2*d y^2) =
          ε * (σ (x+y)*σ (x-y)/(σ x^2*σ y^2))) :
    ∀ x y, h (x+y) + h (x-y) = 2*h x + 2*h y := by
  apply quadratic_all h h0 he
  intro x y hx hy hxy hn
  have hp : x + y ≠ 0 := fun e => hn (eq_neg_of_add_eq_zero_left e)
  have hm : x - y ≠ 0 := sub_ne_zero.mpr hxy
  obtain ⟨ε, hε, r⟩ := ratio x y hx hy hxy hn
  have ne : ε ≠ 0 := by
    intro e
    simp [e] at hε
  have l1 := mulL 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at l1
  have le := mulL ε ε ne ne
  rw [← pow_two, hε] at le
  have lr := congrArg L r
  rw [mulL ε _ ne (div_ne_zero (mul_ne_zero (hs _ hp) (hs _ hm))
    (mul_ne_zero (pow_ne_zero 2 (hs _ hx)) (pow_ne_zero 2 (hs _ hy)))),
    bernRatio L mulL _ _ _ _ (hd _ hp) (hd _ hm) (hd _ hx) (hd _ hy),
    bernRatio L mulL _ _ _ _ (hs _ hp) (hs _ hm) (hs _ hx) (hs _ hy)] at lr
  rw [hh _ hp, hh _ hm, hh _ hx, hh _ hy,
    bernDiv L mulL _ _ (hd _ hp) (hs _ hp), bernDiv L mulL _ _ (hd _ hm) (hs _ hm),
    bernDiv L mulL _ _ (hd _ hx) (hs _ hx), bernDiv L mulL _ _ (hd _ hy) (hs _ hy)]
  linear_combination 2*lr - le - l1

/- Bernardi's leading-term normalization, SW p. 1770, is used via
the factor E = exp(b₂ z²/24), in the disc of log-exp inversion. -/
include mulL in
theorem bernardi_correction (d σ E b₂ z : K) (hd : d ≠ 0)
    (hs : σ ≠ 0) (he : E ≠ 0) (hE : L E = b₂*z^2/24) :
    2*L (d/(σ*E)) = 2*(L (d/σ) - b₂*z^2/24) := by
  rw [bernDiv L mulL _ _ hd (mul_ne_zero hs he), mulL _ _ hs he,
    hE, bernDiv L mulL _ _ hd hs]
  ring

/- Lines 2305–2317 and 2354–2360. Here σ is uncorrected. The local
Bernardi correction is recorded after taking log(exp(b₂ z²/24)). -/
include mulL in
theorem bernardi_pairing (d σ h q : G → K) (x y : G) (b₂ t g : K)
    (dx : d x ≠ 0) (dy : d y ≠ 0) (dp : d (x+y) ≠ 0)
    (sx : σ x ≠ 0) (sy : σ y ≠ 0) (sp : σ (x+y) ≠ 0)
    (hq : q (x+y) = q x + q y)
    (hh : ∀ z, σ z ≠ 0 → h z = 2*(L (d z / σ z) - b₂*q z^2/24))
    (hg : g = L (d (x+y)*σ x*σ y/(d x*d y*σ (x+y))) + t*q y) :
    heightPolar h x y = g - t*q y - b₂/12*q x*q y := by
  unfold heightPolar
  rw [hh _ sp, hh _ sx, hh _ sy, hq, hg,
    bernDiv L mulL _ _ dp sp, bernDiv L mulL _ _ dx sx, bernDiv L mulL _ _ dy sy,
    bernDiv L mulL _ _ (mul_ne_zero (mul_ne_zero dp sx) sy)
      (mul_ne_zero (mul_ne_zero dx dy) sp),
    mulL _ _ (mul_ne_zero dp sx) sy, mulL _ _ dp sx,
    mulL _ _ (mul_ne_zero dx dy) sp, mulL _ _ dx dy]
  ring

end Q484.Height

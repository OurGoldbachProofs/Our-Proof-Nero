import Q484.Signed.SigmaFibres
import Q484.Signed.SigmaDivisor

namespace Q484.Signed

open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing

variable {F M : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F}
    [CommGroup M]

theorem sigma_point_ideal_ne (T : W.Point) : sigmaPointIdeal T ≠ ⊥ := by
  intro ht
  have he := sigma_x_ideal_factor T
  rw [ht, show (⊥ : Ideal W.CoordinateRing) = 0 from rfl, mul_zero] at he
  cases T with
  | zero => exact one_ne_zero he
  | some x y h =>
    have hx : XClass W x = 0 := Ideal.span_singleton_eq_bot.mp he
    exact XClass_ne_zero x hx

/-- The local order is additive on nonzero ideals and is normalized on
point ideals. The principal-ideal comparison is needed only away from
infinity. At infinity the input is the double pole of each x-difference. -/
theorem sigma_isogeny_hfactor (G : AddSubgroup W.Point)
    (ord : W.Point → M →* Multiplicative ℤ) (factor : G → M)
    (v : W.Point → Ideal W.CoordinateRing → ℤ)
    (ha : ∀ P, P ≠ 0 → ∀ I J, I ≠ ⊥ → J ≠ ⊥ → v P (I * J) = v P I + v P J)
    (hn : ∀ P, P ≠ 0 → ∀ T : W.Point, T ≠ 0 →
      v P (sigmaPointIdeal T) = if P = T then 1 else 0)
    (hc : ∀ P, P ≠ 0 → ∀ T : G, T ≠ 0 →
      (ord P (factor T)).toAdd = v P (sigmaXIdeal (T : W.Point)))
    (hp : ∀ T : G, T ≠ 0 → (ord 0 (factor T)).toAdd = -2) :
    ∀ P, ∀ T : G, T ≠ 0 → (ord P (factor T)).toAdd =
      (if P = (T : W.Point) then (1 : ℤ) else 0) +
      (if P = -(T : W.Point) then 1 else 0) - 2 * (if P = 0 then 1 else 0) := by
  intro P T hT
  have ht : (T : W.Point) ≠ 0 := fun h => hT (Subtype.ext h)
  by_cases h : P = 0
  · subst P
    rw [hp T hT, ite_eq_right (Ne.symm ht), ite_eq_right (Ne.symm (neg_ne_zero.mpr ht))]
    norm_num
  rw [hc P h T hT, sigma_x_ideal_factor, ha P h _ _ (sigma_point_ideal_ne _)
    (sigma_point_ideal_ne _), hn P h _ (neg_ne_zero.mpr ht), hn P h _ ht, ite_eq_right h]
  ring

end Q484.Signed

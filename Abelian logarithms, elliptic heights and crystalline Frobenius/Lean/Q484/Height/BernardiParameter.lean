import Mathlib

namespace Q484.Height

variable {p : ℕ} [Fact p.Prime]

/-- Arithmetic valuations take value zero at zero. Separate this case by
injectivity of the map to the inverse limit before comparing exponents. -/
theorem bernardi_valuation_of_reductions (a b : ℤ_[p])
    (h : ∀ n : ℕ, PadicInt.toZModPow n a = 0 ↔ PadicInt.toZModPow n b = 0) :
    a.valuation = b.valuation := by
  have hz : a = 0 ↔ b = 0 := by
    rw [← PadicInt.ext_of_toZModPow, ← PadicInt.ext_of_toZModPow (x := b) (y := 0)]
    exact forall_congr' fun n => by simpa only [map_zero] using h n
  by_cases ha : a = 0
  · rw [hz.mp ha, ha]
  have hb := mt hz.mpr ha
  have he (n : ℕ) : n ≤ a.valuation ↔ n ≤ b.valuation := by
    rw [← PadicInt.mem_span_pow_iff_le_valuation a ha n,
      ← PadicInt.mem_span_pow_iff_le_valuation b hb n,
      ← PadicInt.ker_toZModPow, RingHom.mem_ker, RingHom.mem_ker]
    exact h n
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

variable {G : Type*} [AddCommGroup G] {H : ℕ → Type*} [∀ n, AddCommGroup (H n)]
    (red : ∀ n, G →+ H n) (t : G → ℤ_[p]) (t0 : t 0 = 0)
    (chart : ∀ n x y, red n x = red n y ↔
      PadicInt.toZModPow n (t x) = PadicInt.toZModPow n (t y))

include t0 chart in
/-- On the origin disc the parameter separates reductions at every level.
The reduction maps are additive, while the parameter need not be. -/
theorem bernardi_parameter (x y : G) :
    (t (x-y)).valuation = (t x - t y).valuation := by
  apply bernardi_valuation_of_reductions
  intro n
  have h := chart n (x-y) 0
  rw [t0, map_zero, map_zero, map_sub, sub_eq_zero] at h
  rw [map_sub, sub_eq_zero]
  exact h.symm.trans (chart n x y)

include t0 chart in
theorem bernardi_parameter_rat (T : G → ℚ)
    (ht : ∀ z, (t z : ℚ_[p]) = (T z : ℚ_[p])) (x y : G) :
    padicValRat p (T (x-y)) = padicValRat p (T x - T y) := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (bernardi_parameter red t t0 chart x y)
  change ((t (x-y)).valuation : ℤ) = ((t x - t y).valuation : ℤ) at h
  rw [← PadicInt.valuation_coe, ← PadicInt.valuation_coe, PadicInt.coe_sub,
    ht, ht, ht, ← Rat.cast_sub, Padic.valuation_ratCast, Padic.valuation_ratCast] at h
  exact h


include t0 chart in
theorem bernardi_parameter_pair (T : G → ℚ)
    (ht : ∀ z, (t z : ℚ_[p]) = (T z : ℚ_[p])) (x y : G) :
    padicValRat p (T x - T (-y)) + padicValRat p (T x - T y) =
      padicValRat p (T (x+y)) + padicValRat p (T (x-y)) := by
  rw [← bernardi_parameter_rat red t t0 chart T ht x (-y),
    ← bernardi_parameter_rat red t t0 chart T ht x y, sub_neg_eq_add]



/-- Subtracting the two chart equations at a fixed reduced parameter
leaves the difference of the second coordinates times a unit. -/
theorem bernardi_parameter_second (a₁ a₂ a₃ a₄ a₆ t u s v : ℤ_[p])
    (ht : PadicInt.toZMod t = 0) (hs : PadicInt.toZMod s = 0)
    (hv : PadicInt.toZMod v = 0)
    (e : s - a₁*t*s - a₃*s^2 = t^3 + a₂*t^2*s + a₄*t*s^2 + a₆*s^3)
    (f : v - a₁*u*v - a₃*v^2 = u^3 + a₂*u^2*v + a₄*u*v^2 + a₆*v^3)
    (n : ℕ) (h : PadicInt.toZModPow n t = PadicInt.toZModPow n u) :
    PadicInt.toZModPow n s = PadicInt.toZModPow n v := by
  let D := 1 - a₁*t - a₃*(s+v) - a₂*t^2 - a₄*t*(s+v) - a₆*(s^2+s*v+v^2)
  have unit : IsUnit D := by
    by_contra hn
    have hm : D ∈ IsLocalRing.maximalIdeal ℤ_[p] := hn
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hm
    simp [D,ht,hs,hv] at hm
  have e' := congrArg (PadicInt.toZModPow n) e
  have f' := congrArg (PadicInt.toZModPow n) f
  apply (unit.map (PadicInt.toZModPow n)).mul_right_cancel
  dsimp [D]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, ← h] at e' f' ⊢
  linear_combination e' - f'

include t0 in
theorem bernardi_parameter_projective (s : G → ℤ_[p]) (a₁ a₂ a₃ a₄ a₆ : ℤ_[p])
    (ht : ∀ z, PadicInt.toZMod (t z) = 0) (hs : ∀ z, PadicInt.toZMod (s z) = 0)
    (eq : ∀ z, s z - a₁*t z*s z - a₃*(s z)^2 =
      (t z)^3 + a₂*(t z)^2*s z + a₄*t z*(s z)^2 + a₆*(s z)^3)
    (proj : ∀ n x y, red n x = red n y ↔
      PadicInt.toZModPow n (t x) = PadicInt.toZModPow n (t y) ∧
      PadicInt.toZModPow n (s x) = PadicInt.toZModPow n (s y))
    (x y : G) : (t (x-y)).valuation = (t x - t y).valuation := by
  refine bernardi_parameter red t t0 ?_ x y
  intro n z w
  rw [proj]
  exact ⟨And.left, fun h => ⟨h, bernardi_parameter_second a₁ a₂ a₃ a₄ a₆
    _ _ _ _ (ht z) (hs z) (hs w) (eq z) (eq w) n h⟩⟩

end Q484.Height

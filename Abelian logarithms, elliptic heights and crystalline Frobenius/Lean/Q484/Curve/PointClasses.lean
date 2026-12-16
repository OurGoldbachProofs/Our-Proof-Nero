import Q484.Curve.Point

namespace Q484.Curve

variable {K G : Type*} [Field K] [CommGroup G]

theorem firstFactors (t : K) (h : t ^ 5 = t ^ 3 + 1) :
    t ≠ 0 ∧ t - 1 ≠ 0 ∧ t + 1 ≠ 0 := by
  have H : t * (t-1) * (t+1) * t^2 = 1 := by linear_combination h
  have hn := ne_of_eq_of_ne H one_ne_zero
  exact ⟨fun e => hn (by rw [e]; ring), fun e => hn (by rw [e]; ring),
    fun e => hn (by rw [e]; ring)⟩

theorem secondFactors [CharZero K] (t : K) (h : t ^ 5 = t ^ 3 + 1) :
    secondX t ≠ 0 ∧ secondX t - 1 ≠ 0 ∧ secondX t + 1 ≠ 0 := by
  unfold secondX
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · apply (by norm_num : (7 : K) ≠ 0)
    linear_combination (11 - 10*t + 7*t^2 + 9*t^3 - 11*t^4)*e + (-40 + 19*t + 44*t^2)*h
  · apply (by norm_num : (529 : K) ≠ 0)
    linear_combination (-248 + 244*t - 223*t^2 - 3*t^3 + 148*t^4)*e + (463 - 728*t - 592*t^2)*h
  · apply (by norm_num : (961 : K) ≠ 0)
    linear_combination (244 - 350*t + 313*t^2 + 181*t^3 - 236*t^4)*e + (-1449 + 456*t + 944*t^2)*h

variable (q : Kˣ →* G)

def affineClasses (x : K) (hx : x ≠ 0) (hm : x - 1 ≠ 0) : G × G :=
  (q (Units.mk0 x hx), q (Units.mk0 (x-1) hm))

private theorem sameClass (expTwo : ∀ g : G, g^2 = 1)
    (a b : Kˣ) (z : K) (hz : (a : K) * (b : K) = z^2) : q a = q b := by
  have hn : z ≠ 0 := by
    intro e
    exact mul_ne_zero a.ne_zero b.ne_zero (hz.trans (by rw [e]; ring))
  have he : a * b = (Units.mk0 z hn)^2 := by
    apply Units.ext
    simpa using hz
  have heq : q a * q b = q b * q b := by
    rw [← map_mul, he, map_pow, expTwo, ← sq, expTwo]
  exact mul_right_cancel heq

theorem firstClasses (t : K) (h : t ^ 5 = t ^ 3 + 1) :
    affineClasses q t (firstFactors t h).1 (firstFactors t h).2.1 =
      (q (Units.mk0 t (firstFactors t h).1),
       q (Units.mk0 (t-1) (firstFactors t h).2.1)) := rfl

theorem secondClasses [CharZero K] (expTwo : ∀ g : G, g^2 = 1)
    (t : K) (h : t ^ 5 = t ^ 3 + 1) :
    affineClasses q (secondX t) (secondFactors t h).1 (secondFactors t h).2.1 =
      (q (Units.mk0 (t-1) (firstFactors t h).2.1),
       q (Units.mk0 t (firstFactors t h).1) * q (Units.mk0 (t-1) (firstFactors t h).2.1)) := by
  obtain ⟨hx, hm, _⟩ := secondPointSquares t h
  unfold affineClasses
  simp only [Prod.mk.injEq]
  constructor
  · apply sameClass q expTwo _ _ ((t-1)*(2 + 2*t + t^4))
    change secondX t * (t-1) = _
    rw [hx]
    ring
  · simp only [← map_mul]
    apply sameClass q expTwo _ _ (-2-t+t^2)
    change (secondX t - 1) * (t * (t-1)) = _
    rw [← mul_assoc, hm]

-- The only kernel premise is the defining property of the square quotient.
theorem firstCoordSquare [Module (ZMod 2) (Additive G)]
    (kerSq : ∀ u : Kˣ, q u = 1 → IsSquare (u : K))
    (t : K) (h : t ^ 5 = t ^ 3 + 1)
    (coord : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] Additive G)
    (he : coord (1,0) = Additive.ofMul (q (Units.mk0 t (firstFactors t h).1)))
    (hf : coord (0,1) = Additive.ofMul (q (Units.mk0 (t-1) (firstFactors t h).2.1)))
    (a b : ZMod 2) (hz : coord (a,b) = 0) :
    IsSquare (t^a.val * (t-1)^b.val) := by
  let u := Units.mk0 t (firstFactors t h).1
  let v := Units.mk0 (t-1) (firstFactors t h).2.1
  have decomp : (a,b) = a.val • ((1,0) : ZMod 2 × ZMod 2) + b.val • ((0,1) : ZMod 2 × ZMod 2) := by
    ext <;> simp [nsmul_eq_mul]
  rw [decomp, map_add, map_nsmul, map_nsmul, he, hf] at hz
  have eq : q (u^a.val * v^b.val) = 1 := by
    rw [map_mul, map_pow, map_pow]
    exact congrArg Additive.toMul hz
  simpa [u, v] using kerSq _ eq

end Q484.Curve


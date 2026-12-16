import Mathlib

namespace Q484.Height
open WeierstrassCurve.Affine

variable {G : Type*} [AddCommGroup G] (W : WeierstrassCurve.Affine ℚ)
    (f : G →+ W.Point) (x y : G → ℚ)
    (hxy : ∀ A, A ≠ 0 → ∃ h : W.Nonsingular (x A) (y A), f A = Point.some _ _ h)

include hxy

theorem bernardi_point_neg (A : G) (ha : A ≠ 0) : x (-A) = x A := by
  obtain ⟨_, ea⟩ := hxy A ha
  obtain ⟨_, en⟩ := hxy (-A) (neg_ne_zero.mpr ha)
  rw [map_neg, ea, Point.neg_some, Point.some.injEq] at en
  exact en.1.symm

variable (d : G → ℕ) (den : ∀ A, A ≠ 0 → (x A).den = (d A)^2)
include den

theorem bernardi_point_den_neg (A : G) (ha : A ≠ 0) : d (-A) = d A := by
  have e := den (-A) (neg_ne_zero.mpr ha)
  rw [bernardi_point_neg W f x y hxy A ha, den A ha] at e
  exact (Nat.pow_left_injective (by decide : 2 ≠ 0) e).symm

omit hxy den in
theorem bernardi_log_neg {K : Type*} [Field K] [CharZero K]
    (L : K → K) (mulL : ∀ a b, a ≠ 0 → b ≠ 0 → L (a*b) = L a + L b)
    (a : K) : L (-a) = L a := by
  by_cases h : a = 0
  · simp [h]
  have e := mulL (-a) (-a) (neg_ne_zero.mpr h) (neg_ne_zero.mpr h)
  rw [neg_mul_neg, mulL a a h h, ← two_mul, ← two_mul] at e
  exact mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) e.symm

theorem bernardi_point_even {K : Type*} [Field K] [CharZero K]
    (L : K → K) (mulL : ∀ a b, a ≠ 0 → b ≠ 0 → L (a*b) = L a + L b)
    (σ h : G → K) (odd : ∀ A, A ≠ 0 → σ (-A) = -σ A)
    (hh : ∀ A, A ≠ 0 → h A = 2 * L (((d A : ℚ) : K) / σ A))
    (h0 : h 0 = 0) : ∀ A, h (-A) = h A := by
  intro A
  by_cases ha : A = 0
  · rw [ha, neg_zero, h0]
  rw [hh (-A) (neg_ne_zero.mpr ha), hh A ha, bernardi_point_den_neg W f x y hxy d den A ha,
    odd A ha, div_neg, bernardi_log_neg L mulL]

end Q484.Height

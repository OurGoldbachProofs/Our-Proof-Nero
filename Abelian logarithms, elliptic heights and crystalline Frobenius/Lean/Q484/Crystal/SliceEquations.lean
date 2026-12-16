import Mathlib

namespace Q484.Crystal

variable {R : Type*} [CommRing R]

def sliceEquations (W T : WeierstrassCurve R) (l : Fin 5) (v : Fin 5 → R) : Fin 5 → R :=
  let u := 1 + v 0
  let r := v 1
  let s := v 2
  let t := v 3
  let z := v 4
  ![W.a₁ + 2 * s - u * (T.a₁ + if l = 0 then z else 0),
    W.a₂ - s * W.a₁ + 3 * r - s ^ 2 - u ^ 2 * (T.a₂ + if l = 1 then z else 0),
    W.a₃ + r * W.a₁ + 2 * t - u ^ 3 * (T.a₃ + if l = 2 then z else 0),
    W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 -
      2 * s * t - u ^ 4 * (T.a₄ + if l = 3 then z else 0),
    W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 -
      r * t * W.a₁ - u ^ 6 * (T.a₆ + if l = 4 then z else 0)]


def sliceShift (T : WeierstrassCurve R) (l : Fin 5) (z : R) : WeierstrassCurve R :=
  ⟨T.a₁ + if l = 0 then z else 0, T.a₂ + if l = 1 then z else 0,
   T.a₃ + if l = 2 then z else 0, T.a₄ + if l = 3 then z else 0,
   T.a₆ + if l = 4 then z else 0⟩

noncomputable def sliceChange (v : Fin 5 → R) (hu : IsUnit (1 + v 0)) :
    WeierstrassCurve.VariableChange R :=
  ⟨hu.unit, v 1, v 2, v 3⟩

private theorem slice_cancel (u : Rˣ) (n : ℕ) (a b : R) :
    (↑(u⁻¹) : R) ^ n * a = b ↔ a - (u : R) ^ n * b = 0 := by
  rw [sub_eq_zero]
  constructor
  · rintro rfl
    rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  · rintro rfl
    rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]

theorem sliceEquations_iff (W T : WeierstrassCurve R) (l : Fin 5) (v : Fin 5 → R)
    (hu : IsUnit (1 + v 0)) :
    (∀ i, sliceEquations W T l v i = 0) ↔ sliceChange v hu • W = sliceShift T l (v 4) := by
  have h1 (a b : R) : (↑(hu.unit⁻¹) : R) * a = b ↔ a - (1 + v 0) * b = 0 := by
    simpa only [pow_one, IsUnit.unit_spec] using slice_cancel hu.unit 1 a b
  rw [WeierstrassCurve.ext_iff, WeierstrassCurve.variableChange_def]
  simp only [sliceChange, sliceShift, h1, slice_cancel, IsUnit.unit_spec]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  · rintro ⟨h₀, h₁, h₂, h₃, h₄⟩ i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄

end Q484.Crystal

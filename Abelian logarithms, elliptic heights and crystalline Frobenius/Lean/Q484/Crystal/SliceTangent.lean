import Mathlib

namespace Q484.Crystal

variable {k : Type*} [Field k]

def sliceTangent (W : WeierstrassCurve k) (v : Fin 4 → k) : Fin 5 → k :=
  ![-W.a₁ * v 0 + 2 * v 2,
    -2 * W.a₂ * v 0 - W.a₁ * v 2 + 3 * v 1,
    -3 * W.a₃ * v 0 + W.a₁ * v 1 + 2 * v 3,
    -4 * W.a₄ * v 0 - W.a₃ * v 2 + 2 * W.a₂ * v 1 - W.a₁ * v 3,
    -6 * W.a₆ * v 0 + W.a₄ * v 1 - W.a₃ * v 3]

variable (W : WeierstrassCurve k) (v : Fin 4 → k)

theorem sliceTangent_two_a1 [CharP k 2]
    (ha1 : W.a₁ ≠ 0)
    (h : ∀ i : Fin 5, i ≠ 4 → sliceTangent W v i = 0) : v = 0 := by
  have h2 : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  have h4 : (4 : k) = 0 := by linear_combination 2 * h2
  have hv0 : v 0 = 0 := by
    simpa [sliceTangent, ha1, h2] using h 0 (by decide)
  have hv1 : v 1 = 0 := by
    simpa [sliceTangent, hv0, ha1, h2] using h 2 (by decide)
  have hv2 : v 2 = 0 := by
    simpa [sliceTangent, h2, ha1, hv1] using h 1 (by decide)
  have hv3 : v 3 = 0 := by
    simpa [sliceTangent, h4, hv2, h2, ha1] using h 3 (by decide)
  funext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2
  · exact hv3

theorem sliceTangent_two_a3 [CharP k 2]
    (ha1 : W.a₁ = 0) (ha3 : W.a₃ ≠ 0)
    (h : ∀ i : Fin 5, i ≠ 0 → sliceTangent W v i = 0) : v = 0 := by
  have h2 : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  have h3 : (3 : k) = 1 := by linear_combination h2
  have h4 : (4 : k) = 0 := by linear_combination 2 * h2
  have h6 : (6 : k) = 0 := by linear_combination 3 * h2
  have hv1 : v 1 = 0 := by
    simpa [sliceTangent, h2, ha1, h3] using h 1 (by decide)
  have hv0 : v 0 = 0 := by
    simpa [sliceTangent, h3, ha3, ha1, h2] using h 2 (by decide)
  have hv2 : v 2 = 0 := by
    simpa [sliceTangent, h4, ha3, h2, ha1] using h 3 (by decide)
  have hv3 : v 3 = 0 := by
    simpa [sliceTangent, h6, hv1, ha3] using h 4 (by decide)
  funext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2
  · exact hv3

theorem sliceTangent_three_a2 [CharP k 3]
    (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (ha2 : W.a₂ ≠ 0)
    (h : ∀ i : Fin 5, i ≠ 4 → sliceTangent W v i = 0) : v = 0 := by
  have h3 : (3 : k) = 0 := by simpa using CharP.cast_eq_zero k 3
  have h2 : (2 : k) = -1 := by linear_combination h3
  have hv2 : v 2 = 0 := by
    simpa [sliceTangent, ha1, h2] using h 0 (by decide)
  have hv3 : v 3 = 0 := by
    simpa [sliceTangent, ha3, ha1, h2] using h 2 (by decide)
  have hv0 : v 0 = 0 := by
    simpa [sliceTangent, h2, ha2, ha1, h3] using h 1 (by decide)
  have hv1 : v 1 = 0 := by
    simpa [sliceTangent, hv0, ha3, h2, ha2, ha1] using h 3 (by decide)
  funext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2
  · exact hv3

theorem sliceTangent_three_a4 [CharP k 3]
    (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (ha2 : W.a₂ = 0) (ha4 : W.a₄ ≠ 0)
    (h : ∀ i : Fin 5, i ≠ 1 → sliceTangent W v i = 0) : v = 0 := by
  have h3 : (3 : k) = 0 := by simpa using CharP.cast_eq_zero k 3
  have h2 : (2 : k) = -1 := by linear_combination h3
  have h4 : (4 : k) = 1 := by linear_combination h3
  have hv2 : v 2 = 0 := by
    simpa [sliceTangent, ha1, h2] using h 0 (by decide)
  have hv3 : v 3 = 0 := by
    simpa [sliceTangent, ha3, ha1, h2] using h 2 (by decide)
  have hv0 : v 0 = 0 := by
    simpa [sliceTangent, h4, ha4, ha3, ha2, ha1] using h 3 (by decide)
  have hv1 : v 1 = 0 := by
    simpa [sliceTangent, hv0, ha4, ha3] using h 4 (by decide)
  funext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2
  · exact hv3

theorem sliceTangent_large_a4 [NeZero (2 : k)] [NeZero (3 : k)]
    (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (ha2 : W.a₂ = 0) (ha4 : W.a₄ ≠ 0)
    (h : ∀ i : Fin 5, i ≠ 4 → sliceTangent W v i = 0) : v = 0 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne _
  have h3 : (3 : k) ≠ 0 := NeZero.ne _
  have h4 : (4 : k) ≠ 0 := by
    rw [show (4 : k) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hv2 : v 2 = 0 := by
    simpa [sliceTangent, ha1, h2] using h 0 (by decide)
  have hv3 : v 3 = 0 := by
    simpa [sliceTangent, ha3, ha1, h2] using h 2 (by decide)
  have hv1 : v 1 = 0 := by
    simpa [sliceTangent, ha2, ha1, h3] using h 1 (by decide)
  have hv0 : v 0 = 0 := by
    simpa [sliceTangent, h4, ha4, ha3, ha2, ha1] using h 3 (by decide)
  funext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2
  · exact hv3

theorem sliceTangent_large_a6 [NeZero (2 : k)] [NeZero (3 : k)]
    (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (ha2 : W.a₂ = 0) (ha4 : W.a₄ = 0) (ha6 : W.a₆ ≠ 0)
    (h : ∀ i : Fin 5, i ≠ 3 → sliceTangent W v i = 0) : v = 0 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne _
  have h3 : (3 : k) ≠ 0 := NeZero.ne _
  have h6 : (6 : k) ≠ 0 := by
    rw [show (6 : k) = 2 * 3 by norm_num]
    exact mul_ne_zero h2 h3
  have hv2 : v 2 = 0 := by
    simpa [sliceTangent, ha1, h2] using h 0 (by decide)
  have hv3 : v 3 = 0 := by
    simpa [sliceTangent, ha3, ha1, h2] using h 2 (by decide)
  have hv1 : v 1 = 0 := by
    simpa [sliceTangent, ha2, ha1, h3] using h 1 (by decide)
  have hv0 : v 0 = 0 := by
    simpa [sliceTangent, h6, ha6, ha4, ha3] using h 4 (by decide)
  funext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2
  · exact hv3

end Q484.Crystal


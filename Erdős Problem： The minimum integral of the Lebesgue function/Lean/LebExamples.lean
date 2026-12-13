import LebExamplesIntegrals
import LebExamplesOpt
open Real MeasureTheory
open scoped Real BigOperators
noncomputable section
namespace Leb.Examples

theorem endpoint_integral : integral (two 1) = 2 := by
  rw [two_integral (by norm_num) le_rfl]; norm_num

theorem minimum_two : minimum 2 = 2 := by
  unfold minimum
  have h : (2 : ℝ) ∈ {u | ∃ x : Fin 2 → ℝ, Good x ∧ integral x = u} :=
    ⟨two 1,good_two (by norm_num) le_rfl,endpoint_integral⟩
  have lb : ∀ u ∈ {u : ℝ | ∃ x : Fin 2 → ℝ, Good x ∧ integral x = u}, 2 ≤ u := by
    rintro _ ⟨x,hx,rfl⟩
    exact two_le_integral (by decide) hx.1
  exact le_antisymm (csInf_le ⟨2,lb⟩ h) (le_csInf ⟨_,h⟩ lb)

theorem zeros_two : zeros 2 = two (Real.sqrt 2 / 2) := by
  funext j
  fin_cases j
  · norm_num [zeros, angle, two]
    convert Real.cos_pi_div_four using 2
    ring
  · norm_num [zeros, angle, two]
    rw [← Real.cos_pi_div_four, ← Real.cos_pi_sub]
    congr 1
    ring

theorem two_penalty :
    integral (zeros 2) - minimum 2 = 3/Real.sqrt 2 - 2 := by
  rw [zeros_two, minimum_two, two_integral (by positivity)
    (by have h : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num); linarith)]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem zeros_three : zeros 3 = three (Real.sqrt 3 / 2) := by
  funext j
  fin_cases j
  · norm_num [zeros, angle, three]
    convert Real.cos_pi_div_six using 2
    ring
  · norm_num [zeros, angle, three]
    convert Real.cos_pi_div_two using 2
    ring
  · norm_num [zeros, angle, three]
    rw [← Real.cos_pi_div_six, ← Real.cos_pi_sub]
    congr 1
    ring

theorem three_chebyshev :
    integral (zeros 3) = 3 * Real.sqrt 3 / 2 - 2/9 := by
  rw [zeros_three, three_integral (by positivity)
    (by have h : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num); linarith),
    div_pow,Real.sq_sqrt (by norm_num)]
  ring

theorem three_optimal :
    integral (three bestNode) = 9/2*bestNode - 2 := by
  rw [three_integral bestNode_pos bestNode_le_one]
  apply sub_eq_zero.mp
  rw [three_difference bestNode_pos]
  simp

theorem three_strict {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hne : bestNode ≠ b) :
    integral (three bestNode) < integral (three b) := by
  rw [three_optimal,three_integral hb hb',← sub_pos,three_difference hb]
  have hp := bestNode_pos
  have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
  positivity

theorem three_minimum :
    IsLeast {v : ℝ | ∃ b ∈ Set.Ioc (0 : ℝ) 1, integral (three b) = v}
      (9/2*bestNode - 2) := by
  refine ⟨⟨bestNode, ⟨bestNode_pos,bestNode_le_one⟩,three_optimal⟩,?_⟩
  rintro _ ⟨b,hb,rfl⟩
  rw [← three_optimal]
  by_cases h : bestNode = b
  · rw [h]
  · exact (three_strict hb.1 hb.2 h).le

theorem three_gain : integral (three bestNode) < integral (zeros 3) := by
  rw [zeros_three]
  exact three_strict (by positivity)
    (by have h : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num); linarith)
    bestNode_ne_chebyshev

#print axioms minimum_two
#print axioms two_penalty
#print axioms three_minimum
#print axioms three_chebyshev
#print axioms three_gain
end Leb.Examples

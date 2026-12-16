import Mathlib

namespace Q484.Crystal

theorem integral_ball {F K : Type*} [Field F] [NormedField K] [IsUltrametricDist K]
    [Algebra F K] (L : IntermediateField F K) :
    ∃ B : Subring K, (∀ x : K, x ∈ B ↔ x ∈ L ∧ ‖x‖ ≤ 1) ∧ IsLocalRing B ∧
      ∀ x : B, IsUnit x ↔ ‖(x : K)‖ = 1 := by
  let B : Subring K := {
    carrier := {x | x ∈ L ∧ ‖x‖ ≤ 1}
    zero_mem' := ⟨L.zero_mem, by simp⟩
    one_mem' := ⟨L.one_mem, by simp⟩
    add_mem' := fun {x y} hx hy => ⟨L.add_mem hx.1 hy.1,
      (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx.2 hy.2)⟩
    neg_mem' := fun {x} hx => ⟨L.neg_mem hx.1, by rw [norm_neg]; exact hx.2⟩
    mul_mem' := fun {x y} hx hy => ⟨L.mul_mem hx.1 hy.1, by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg x) hy.2).trans hx.2⟩ }
  have bound (x : B) : ‖(x : K)‖ ≤ 1 := x.property.2
  have unit (x : B) : IsUnit x ↔ ‖(x : K)‖ = 1 := by
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
      have hxy : (x : K) * (y : K) = 1 := congrArg Subtype.val hy
      refine le_antisymm (bound x) ?_
      calc
        1 = ‖(x : K) * (y : K)‖ := by rw [hxy, norm_one]
        _ ≤ ‖(x : K)‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (bound y)
    · intro hx
      have hn : (x : K) ≠ 0 := by intro h; simp [h] at hx
      refine isUnit_iff_exists_inv.mpr ⟨⟨(x : K)⁻¹, L.inv_mem x.property.1,
        by simp [norm_inv, hx]⟩, ?_⟩
      exact Subtype.ext (mul_inv_cancel₀ hn)
  refine ⟨B, fun _ => Iff.rfl, ?_, unit⟩
  constructor
  all_goals try infer_instance
  intro x y h
  rw [unit, unit]
  have hxy : (x : K) + (y : K) = 1 := congrArg Subtype.val h
  have hmax := IsUltrametricDist.norm_add_le_max (x : K) (y : K)
  rw [hxy, norm_one, le_max_iff] at hmax
  exact hmax.imp (le_antisymm (bound x)) (le_antisymm (bound y))

end Q484.Crystal

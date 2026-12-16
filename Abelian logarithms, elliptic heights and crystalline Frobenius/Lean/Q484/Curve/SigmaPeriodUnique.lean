import Mathlib

namespace Q484.Curve

theorem sigmaPeriodUnique {d : ℕ} (b : Fin (2*d) → Fin d → ℂ)
    (f g : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (h : ∀ x, f x - g x ∈ AddSubgroup.closure (Set.range b)) : f = g := by
  apply LinearMap.ext
  intro x
  by_contra hne
  let v := f x - g x
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have mem (z : ℂ) : z • v ∈ Submodule.span ℤ (Set.range b) := by
    change z • (f x - g x) ∈ (Submodule.span ℤ (Set.range b)).toAddSubgroup
    rw [Submodule.span_int_eq_addSubgroupClosure,smul_sub,← map_smul,← map_smul]
    exact h _
  let j : ℂ → Submodule.span ℤ (Set.range b) := fun z => ⟨z • v,mem z⟩
  have hj : Function.Injective j := by
    intro z w he
    exact smul_left_injective ℂ hv (congrArg Subtype.val he)
  letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  letI : Uncountable ↥(Submodule.span ℤ (Set.range b)) := hj.uncountable
  exact (show ¬Countable ↥(Submodule.span ℤ (Set.range b)) from not_countable) inferInstance

end Q484.Curve

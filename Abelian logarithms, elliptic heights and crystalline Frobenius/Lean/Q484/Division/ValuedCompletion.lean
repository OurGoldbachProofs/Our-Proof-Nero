import Mathlib

namespace Q484.Division
open UniformSpace
noncomputable section

variable {F : Type*} [Field F] (a : AbsoluteValue F ℝ)

/-- Completion at the selected absolute value, including the trivial case. -/
abbrev ValuedCompletion := Completion (WithAbs a)

instance valuedCompletion_algebra : Algebra F (ValuedCompletion a) :=
  (Completion.coeRingHom.comp (WithAbs.equiv a).symm.toRingHom).toAlgebra

instance valuedCompletion_charZero [CharZero F] : CharZero (ValuedCompletion a) :=
  charZero_of_injective_algebraMap (algebraMap F (ValuedCompletion a)).injective

theorem norm_valuedCompletion (x : F) :
    ‖algebraMap F (ValuedCompletion a) x‖ = a x :=
  Completion.norm_coe ((WithAbs.equiv a).symm x)

theorem denseRange_valuedCompletion :
    DenseRange (algebraMap F (ValuedCompletion a)) := by
  apply (Completion.denseRange_coe (α := WithAbs a)).mono
  rintro _ ⟨x, rfl⟩
  exact ⟨WithAbs.equiv a x, rfl⟩

theorem valuedCompletion_ultra (h : IsNonarchimedean a) :
    IsUltrametricDist (ValuedCompletion a) := by
  constructor
  intro x y z
  refine Completion.induction_on₃ x y z (p := fun u v w =>
    dist u w ≤ max (dist u v) (dist v w)) ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  intro u v w
  rw [Completion.dist_eq, Completion.dist_eq, Completion.dist_eq,
    dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have he : ‖(u - v) + (v - w)‖ ≤ max ‖u - v‖ ‖v - w‖ :=
    h (WithAbs.equiv a (u - v)) (WithAbs.equiv a (v - w))
  rwa [sub_add_sub_cancel] at he

end
end Q484.Division

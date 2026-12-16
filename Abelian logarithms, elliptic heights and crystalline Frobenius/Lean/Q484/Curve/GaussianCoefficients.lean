import Q484.Curve.AlgebraicPermutation

namespace Q484.Curve
noncomputable section

private abbrev Qbar := AlgebraicClosure ℚ

def algebraicConjAlg : Qbar ≃ₐ[ℚ] Qbar :=
  { algebraicConj with
    commutes' := fun x => by simp }

@[simp] theorem algebraicConjAlg_apply (x : Qbar) :
    algebraicConjAlg x = algebraicConj x := rfl

theorem algebraicConjAlg_I : algebraicConjAlg algebraicI = -algebraicI :=
  algebraicConj_I

theorem algebraicI_sign (σ : Qbar ≃ₐ[ℚ] Qbar) :
    σ algebraicI = algebraicI ∨ σ algebraicI = -algebraicI := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, algebraicI_sq, map_neg, map_one]

theorem algebraicI_ne_zero : algebraicI ≠ 0 := by
  intro h
  have e := algebraicI_sq
  simp [h] at e

theorem gaussianCoefficients_eq_iff (x y u v : ℚ) :
    (x : Qbar) + y * algebraicI = (u : Qbar) + v * algebraicI ↔ x = u ∧ y = v := by
  constructor
  · intro h
    have hc := congrArg algebraicConj h
    rw [map_add, map_add, map_mul, map_mul, algebraicConj_I, map_ratCast,
      map_ratCast, map_ratCast, map_ratCast] at hc
    have hx : (x : Qbar) = (u : Qbar) := by linear_combination (h + hc) / 2
    rw [hx] at h
    have hy := mul_right_cancel₀ algebraicI_ne_zero (add_left_cancel h)
    exact ⟨Rat.cast_injective hx, Rat.cast_injective hy⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem gaussianCoefficients_unique (z : Qbar)
    (hz : z ∈ IntermediateField.adjoin ℚ ({algebraicI} : Set Qbar)) :
    ∃! p : ℚ × ℚ, z = (p.1 : Qbar) + p.2 * algebraicI := by
  have hm : z ∈ Algebra.adjoin ℚ ({algebraicI} : Set Qbar) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) algebraicI)]
    exact hz
  have he : ∃ x y : ℚ, z = (x : Qbar) + y * algebraicI := by
    clear hz
    induction hm using Algebra.adjoin_induction with
    | mem a ha =>
      obtain rfl := Set.mem_singleton_iff.mp ha
      exact ⟨0,1,by simp⟩
    | algebraMap a => exact ⟨a,0,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨x,y,rfl⟩ := ha
      obtain ⟨u,v,rfl⟩ := hb
      exact ⟨x+u,y+v,by push_cast; ring⟩
    | mul a b _ _ ha hb =>
      obtain ⟨x,y,rfl⟩ := ha
      obtain ⟨u,v,rfl⟩ := hb
      refine ⟨x*u-y*v,x*v+y*u,?_⟩
      push_cast
      linear_combination (y : Qbar) * v * algebraicI_sq
  obtain ⟨x,y,h⟩ := he
  refine ⟨(x,y),h,?_⟩
  rintro ⟨u,v⟩ hv
  exact Prod.ext_iff.mpr ((gaussianCoefficients_eq_iff u v x y).mp (hv.symm.trans h))

end
#print axioms gaussianCoefficients_unique
end Q484.Curve


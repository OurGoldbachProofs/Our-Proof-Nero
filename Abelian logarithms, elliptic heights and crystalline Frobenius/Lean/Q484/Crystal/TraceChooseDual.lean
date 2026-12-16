import Q484.Crystal.TraceTangentChoice

namespace Q484.Crystal

theorem trace_choose_dual {k R : Type*} [Field k] [Ring R]
    (p : ℕ) [Fact p.Prime] [CharP k p] (τ : R →+* k)
    (α : R) (t n : ℤ) (quadratic : α^2 - (t : R)*α + (n : R) = 0)
    (disc : t^2 < 4*n) (nonScalar : ∀ z : ℤ, α ≠ (z : R)) :
    ∃ m : ℤ, 0 < m^2+t*m+n ∧ (∀ b : ℤ, b^2 ≠ m^2+t*m+n) ∧
      (∀ z : ℤ, α+(m : R) ≠ (z : R)) ∧
      τ ((t : R) - α + (m : R)) ≠ 0 ∧
      ((t : R) - α + (m : R)) * (α + (m : R)) = ((m^2+t*m+n : ℤ) : R) := by
  have pair : τ α * ((t : k) - τ α) = (n : k) := by
    have e := congrArg τ quadratic
    rw [map_add,map_sub,map_pow,map_mul,map_intCast,map_intCast,map_zero] at e
    linear_combination -e
  obtain ⟨m,hm,hs,hy⟩ := trace_tangent_shift p t n (τ α) ((t : k) - τ α)
    (by ring) pair disc
  refine ⟨m,hm,hs,?_,?_,?_⟩
  · intro z eq
    apply nonScalar (z-m)
    rw [Int.cast_sub]
    exact eq_sub_of_add_eq eq
  · rw [map_add,map_sub,map_intCast,map_intCast]
    exact hy
  · have comm : (m : R) * α = α * (m : R) := (Int.cast_commute m α).eq
    have sq : (t : R)*α - α^2 = (n : R) := by
      have e := eq_neg_of_add_eq_zero_left quadratic
      rw [← neg_sub, e,neg_neg]
    push_cast
    rw [add_mul,sub_mul,mul_add,mul_add,mul_add,comm]
    rw [show (m : R) ^ 2 = (m : R) * (m : R) by rw [pow_two],← sq,pow_two]
    abel

end Q484.Crystal

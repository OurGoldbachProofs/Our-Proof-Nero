import Q473Plus.Exact.JointKernel

namespace Q473Plus.Exact
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

theorem centralTrace (S : Set (Module.End K V)) (z : Module.End K V)
    (central : ∀ a ∈ S, z*a = a*z)
    (perfect : z ∈ Submodule.span K {w | ∃ a ∈ S, ∃ b ∈ S, a*b-b*a = w})
    (simple : ∀ T : Submodule K V, T ≠ ⊥ → invariantSet S T → T = ⊤) :
    z = 0 := by
  by_cases h : LinearMap.ker z = ⊥
  · by_cases ht : Nontrivial V
    · let u := ((LinearMap.isUnit_iff_ker_eq_bot z).mpr h).unit
      let w := (↑(u⁻¹) : Module.End K V)
      have wz : w*z = 1 := u.inv_mul
      have zw : z*w = 1 := u.mul_inv
      have commute (a : Module.End K V) (ha : a ∈ S) : w*a = a*w := by
        calc
          w*a = w*(a*z)*w := by rw [← mul_assoc,mul_assoc (w*a),zw,mul_one]
          _ = a*w := by rw [← central _ ha,← mul_assoc,wz,one_mul]
      have tracezero (x : Module.End K V)
          (hx : x ∈ Submodule.span K {y | ∃ a ∈ S, ∃ b ∈ S, a*b-b*a = y}) :
          LinearMap.trace K V (w*x) = 0 := by
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨a,ha,b,hb,rfl⟩ := hy
          rw [mul_sub,map_sub,← mul_assoc,commute a ha,mul_assoc,
            LinearMap.trace_mul_comm K a,← mul_assoc,sub_self]
        | zero => simp
        | add y t _ _ hy ht' => rw [mul_add,map_add,hy,ht',add_zero]
        | smul c y _ hy => rw [mul_smul_comm,map_smul,hy,smul_zero]
      have contradiction := tracezero z perfect
      rw [wz,LinearMap.trace_one] at contradiction
      exact ((Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := V)).ne') contradiction).elim
    · letI : Subsingleton V := not_nontrivial_iff_subsingleton.mp ht
      exact Subsingleton.elim _ _
  · apply LinearMap.ker_eq_top.mp
    apply simple _ h
    intro a ha x hx
    change (z*a) x = 0
    rw [central _ ha,mul_apply_eq_comp,show z x = 0 from hx,map_zero]

end Q473Plus.Exact

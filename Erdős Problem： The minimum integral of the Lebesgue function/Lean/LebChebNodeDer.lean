import LebChebNodePoly
open Real
noncomputable section
namespace Leb
variable {n : ℕ}

def chebOmit (j : Fin n) (t : ℝ) := (2 : ℝ)^(n-1) *
  ∏ i ∈ Finset.univ.erase j, (Real.cos t - zeros n i)

theorem cheb_factor (j : Fin n) (t : ℝ) :
    (Real.cos t - zeros n j) * chebOmit j t = Real.cos (n*t) := by
  rw [← cheb_prod_cos (Fin.pos j)]
  unfold chebOmit
  rw [mul_left_comm, Finset.mul_prod_erase _ (fun i => Real.cos t - zeros n i) (Finset.mem_univ j)]

theorem cheb_angle_mem (j : Fin n) : angle n j ∈ Set.Ioo 0 π := by
  have hj : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
  have hn : (0:ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) j.val]
  unfold angle
  refine ⟨by positivity,(div_lt_iff₀ hn).mpr ?_⟩
  rw [mul_comm π]
  exact mul_lt_mul_of_pos_right (by linarith) Real.pi_pos

theorem cheb_omit_abs (j : Fin n) :
    Real.sin (angle n j) * |chebOmit j (angle n j)| = n := by
  have d : DifferentiableAt ℝ (chebOmit j) (angle n j) := by
    unfold chebOmit
    fun_prop
  have e := ((Real.hasDerivAt_cos (angle n j)).sub_const (zeros n j)).mul d.hasDerivAt
  rw [show ((fun t => Real.cos t - zeros n j) * chebOmit j) =
       (fun t : ℝ => Real.cos (n*t)) from funext (cheb_factor j)] at e
  have u := e.unique (((hasDerivAt_id' (angle n j)).const_mul (n:ℝ)).cos)
  simp only [zeros,sub_self,zero_mul,add_zero,mul_one] at u
  have s := Real.sin_sq_add_cos_sq ((n:ℝ)*angle n j)
  rw [cheb_cos_angle] at s
  have h : |Real.sin ((n:ℝ)*angle n j)| = 1 := by
    nlinarith [sq_abs (Real.sin ((n:ℝ)*angle n j)),abs_nonneg (Real.sin ((n:ℝ)*angle n j))]
  have hh := congrArg abs u
  have hs := Real.sin_pos_of_pos_of_lt_pi (cheb_angle_mem j).1 (cheb_angle_mem j).2
  simpa [abs_mul,abs_of_pos hs,h] using hh
#print axioms cheb_omit_abs
end Leb

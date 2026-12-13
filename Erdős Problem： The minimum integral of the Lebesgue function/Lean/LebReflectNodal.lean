import LebBase
open Real
noncomputable section
namespace Leb
variable {n : ℕ} {x : Fin n → ℝ}

theorem nodal_factor (x : Fin n → ℝ) (j : Fin n) (y : ℝ) :
    nodal x y = (y - x j) * (2^(n-1) * ∏ k ∈ Finset.univ.erase j, (y - x k)) := by
  unfold nodal
  rw [← Finset.mul_prod_erase Finset.univ (fun k => y - x k) (Finset.mem_univ j)]
  ring

theorem nodal_deriv (x : Fin n → ℝ) (j : Fin n) :
    deriv (nodal x) (x j) = 2^(n-1) * ∏ k ∈ Finset.univ.erase j, (x j - x k) := by
  have h : Differentiable ℝ (fun y : ℝ => 2^(n-1) * ∏ k ∈ Finset.univ.erase j, (y - x k)) := by
    fun_prop
  rw [funext (nodal_factor x j)]
  simpa using! (((hasDerivAt_id' (x j)).sub_const (x j)).mul (h (x j)).hasDerivAt).deriv

theorem nodal_deriv_ne (hx : Function.Injective x) (j : Fin n) :
    deriv (nodal x) (x j) ≠ 0 := by
  rw [nodal_deriv]
  exact mul_ne_zero (by positivity) (Finset.prod_ne_zero_iff.mpr fun k hk =>
    sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hk).1 (hx h.symm)))

theorem basis_mul_deriv (hx : Function.Injective x) (j : Fin n) (y : ℝ) :
    nodal x y = basis x j y * deriv (nodal x) (x j) * (y - x j) := by
  have hz : (∏ k ∈ Finset.univ.erase j, (x j - x k)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun k hk =>
      sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hk).1 (hx h.symm))
  rw [nodal_factor x j, basis, Finset.prod_div_distrib, nodal_deriv]
  field_simp

theorem basis_ratio (x : Fin n → ℝ) (j : Fin n) {y : ℝ} (hy : y ≠ x j) :
    basis x j y = nodal x y / ((y - x j) * deriv (nodal x) (x j)) := by
  rw [basis, Finset.prod_div_distrib, nodal_factor x j, nodal_deriv,
    mul_div_mul_left _ _ (sub_ne_zero.mpr hy), mul_div_mul_left _ _ (by positivity)]

theorem cos_phi (hx : Interior x) (j : Fin n × Bool) : Real.cos (phi x j) = x j.1 := by
  unfold phi
  split <;> simp [Real.cos_arccos (hx.2 j.1).1.le (hx.2 j.1).2.le]

theorem sin_phi_ne (hx : Interior x) (j : Fin n × Bool) : Real.sin (phi x j) ≠ 0 := by
  intro e
  have sq := Real.sin_sq_add_cos_sq (phi x j)
  rw [e, cos_phi hx] at sq
  nlinarith [(hx.2 j.1).1,(hx.2 j.1).2]

theorem p_phi (hx : Interior x) (j : Fin n × Bool) : p x (phi x j) = 0 := by
  rw [p, cos_phi hx, nodal_factor x j.1, sub_self, zero_mul]

theorem nodal_diff (x : Fin n → ℝ) : Differentiable ℝ (nodal x) := by
  unfold nodal
  fun_prop

theorem p_hasDerivAt (x : Fin n → ℝ) (t : ℝ) : HasDerivAt (p x) (deriv (p x) t) t :=
  ((nodal_diff x).comp Real.differentiable_cos t).hasDerivAt

theorem p_deriv (x : Fin n → ℝ) (t : ℝ) :
    deriv (p x) t = -Real.sin t * deriv (nodal x) (Real.cos t) := by
  rw [mul_comm]
  exact (((nodal_diff x) (Real.cos t)).hasDerivAt.comp t (Real.hasDerivAt_cos t)).deriv

theorem p_deriv_ne (hx : Interior x) (j : Fin n × Bool) :
    deriv (p x) (phi x j) ≠ 0 := by
  rw [p_deriv, cos_phi hx]
  exact mul_ne_zero (neg_ne_zero.mpr (sin_phi_ne hx j)) (nodal_deriv_ne hx.1 _)

theorem atom_eq (hx : Interior x) (j : Fin n × Bool) :
    atom x j = 1 / |deriv (nodal x) (x j.1)| := by
  rw [atom, w, p_deriv, cos_phi hx, abs_mul, abs_neg]
  have h := abs_ne_zero.mpr (sin_phi_ne hx j)
  have k := abs_ne_zero.mpr (nodal_deriv_ne hx.1 j.1)
  field_simp

#print axioms atom_eq
#print axioms basis_mul_deriv
#print axioms basis_ratio
end Leb

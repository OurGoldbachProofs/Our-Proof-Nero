import Q484.Mixed.InverseExp
import Q484.Mixed.Units

namespace Q484.Height
open Filter Topology NormedSpace

/-- Logarithms valued in an arbitrary characteristic-zero overfield agree
on all rational local units once they agree on a neighborhood of one. -/
theorem bernardi_log_comparison {K : Type*} [Field K] [CharZero K]
    (p : ℕ) [Fact p.Prime] (f g : ℚ_[p]ˣ →* Multiplicative K)
    (hp : ∀ x : ℚ_[p]ˣ, (x : ℚ_[p]) = p → f x = g x)
    (near : ∀ᶠ d : ℚ_[p] in 𝓝 0, ∀ x : ℚ_[p]ˣ, (x : ℚ_[p]) = exp d → f x = g x) :
    f = g := by
  obtain ⟨_,_,_,ho⟩ := Q484.Mixed.padic_exp_local_inverse p ℚ_[p]
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (ho _ near)
  have h0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  let π := Units.mk0 (p : ℚ_[p]) h0
  apply MonoidHom.ext
  intro x
  let z := (x : ℚ_[p]).valuation
  let t := x / π^z
  have ht : (t : ℚ_[p]) = (x : ℚ_[p]) / (p : ℚ_[p])^z := by
    simp [t,π,Units.val_div_eq_div_val,Units.val_zpow_eq_zpow_val]
  have hn : ‖(t : ℚ_[p])‖ = 1 := by
    rw [ht,norm_div,norm_zpow,Padic.norm_p,inv_zpow,← zpow_neg,
      ← Padic.norm_eq_zpow_neg_valuation x.ne_zero,div_self (norm_ne_zero_iff.mpr x.ne_zero)]
  obtain ⟨n,hn',_,h⟩ := Q484.Mixed.exists_common_unit_power (fun _ : Unit => (t : ℚ_[p]))
    (fun _ => hn) 1 Nat.one_pos ε hε
  obtain ⟨d,hd,he⟩ := hs (show ((t^n : ℚ_[p]ˣ) : ℚ_[p]) ∈ Metric.ball (1 : ℚ_[p]) ε by
    rw [Metric.mem_ball,dist_eq_norm,Units.val_pow_eq_pow_val]
    exact h ())
  have eq : f (t^n) = g (t^n) := hd _ he.symm
  rw [map_pow,map_pow] at eq
  have et : f t = g t := by
    apply Multiplicative.toAdd.injective
    apply mul_left_cancel₀ (show (n : K) ≠ 0 by exact_mod_cast hn'.ne')
    rw [← nsmul_eq_mul,← nsmul_eq_mul]
    exact congrArg Multiplicative.toAdd eq
  have ex : x = t * π^z := (div_mul_cancel x (π^z)).symm
  rw [ex,map_mul,map_mul,map_zpow,map_zpow,et,hp π rfl]

end Q484.Height

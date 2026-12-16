import Q484.Height.Action

namespace Q484.Height

variable {K : Type*} [Field K]

/-- A common orientation for the pure columns fixes the scalar at
the pair of coordinate vectors, independently of the character. -/
theorem oriented_weil (B : (K × K) →ₗ[K] (K × K) →ₗ[K] K)
    (alternating : ∀ v, B v v = 0) (v w : K × K) :
    B v w = B (1,0) (0,1) * markDet v w := by
  have h (x : K × K) : x = x.1 • (1,0) + x.2 • (0,1) := by
    apply Prod.ext <;> simp
  have swap : B (0,1) (1,0) = -B (1,0) (0,1) := by
    have hsum := alternating ((1,0) + (0,1))
    simp only [map_add,LinearMap.add_apply,alternating,zero_add,add_zero] at hsum
    linear_combination hsum
  conv_lhs =>
    rw [h v,h w]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    alternating,swap,smul_eq_mul,markDet]
  ring

theorem oriented_weil_nonzero (B : (K × K) →ₗ[K] (K × K) →ₗ[K] K)
    (alternating : ∀ v, B v v = 0)
    (nondegenerate : ∀ v, (∀ w, B v w = 0) → v = 0) :
    B (1,0) (0,1) ≠ 0 := by
  intro h
  have hv := nondegenerate (1,0) (fun w => by rw [oriented_weil B alternating,h,zero_mul])
  exact one_ne_zero (show (1 : K) = 0 from congrArg Prod.fst hv)

end Q484.Height



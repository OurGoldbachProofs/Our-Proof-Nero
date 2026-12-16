import Q484.Stopping.ActualIndex

namespace Q484.Stopping

/-- Reduce the columns of an integral linear map modulo N. -/
theorem reduce_map {ι κ : Type} [Fintype ι] [Fintype κ] (N : ℕ) [NeZero N]
    (f : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    ∃ g : (ι → ZMod N) →+ (κ → ZMod N),
      ∀ x, g (reduceIntegral N x) = reduceIntegral N (f x) := by
  classical
  let g : (ι → ZMod N) →+ (κ → ZMod N) :=
    { toFun := fun v j => ∑ i, v i * (f (Pi.single i 1) j : ZMod N)
      map_zero' := by funext j; simp
      map_add' := by intro v w; funext j; simp [add_mul, Finset.sum_add_distrib] }
  refine ⟨g, fun x => ?_⟩
  have hx : (∑ i, x i • (Pi.single i 1 : ι → ℤ)) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have hf := congrArg f hx
  rw [map_sum] at hf
  rw [← hf]
  funext j
  change (∑ i, (x i : ZMod N) * (f (Pi.single i 1) j : ZMod N)) =
    (((∑ i, f (x i • Pi.single i 1)) j : ℤ) : ZMod N)
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply]
  simp

end Q484.Stopping


import Q484.Rank.EndTensor
import Q484.Rank.TensorLog

namespace Q484.Rank

attribute [local instance] endTensorModule

variable {S G K V : Type*} [Ring S] [AddCommGroup G] [Module S G]
  [Field K] [CharZero K] [AddCommGroup V] [Module K V] [Module ℚ V]

/-- Rational endomorphism compatibility follows by clearing the endomorphism
and point denominators independently. -/
theorem rationalLift_endTensor (g : G →+ V)
    (T : TensorProduct ℤ ℚ S →+ (V →ₗ[K] V))
    (h : ∀ (s : S) (x : G), T (rationalTensor S s) (g x) = g (s • x))
    (d : TensorProduct ℤ ℚ S) (v : TensorProduct ℤ ℚ G) :
    rationalLift g (d • v) = T d (rationalLift g v) := by
  obtain ⟨n, hn, s, hs⟩ := rationalTensor_denominator d
  obtain ⟨a, ha, x, hx⟩ := rationalTensor_denominator v
  have hint : rationalLift g (d • rationalTensor G x) = T d (g x) := by
    have hz := congrArg (rationalLift g) (endTensor_zsmul d n s hs x)
    rw [map_zsmul, rationalLift_apply, ← h s x, ← hs, map_zsmul,
      LinearMap.smul_apply, ← sub_eq_zero, ← smul_sub, ← Int.cast_smul_eq_zsmul ℚ] at hz
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn))
  let action : TensorProduct ℤ ℚ G →+ TensorProduct ℤ ℚ G :=
    { toFun := fun z => d • z
      map_zero' := smul_zero d
      map_add' := smul_add d }
  have hz : a • (rationalLift g (action v) - T d (rationalLift g v)) = 0 := by
    rw [smul_sub, ← map_zsmul, ← map_zsmul action, ← map_zsmul (T d),
      ← map_zsmul, hx, rationalLift_apply, sub_eq_zero]
    exact hint
  rw [← Int.cast_smul_eq_zsmul ℚ] at hz
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by exact_mod_cast ha))

end Q484.Rank

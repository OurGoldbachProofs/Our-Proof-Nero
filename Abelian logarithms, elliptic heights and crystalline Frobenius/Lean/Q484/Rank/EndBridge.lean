import Q484.Rank.EndTensor
import Q484.Rank.TensorLog

namespace Q484.Rank

attribute [local instance] endTensorModule

variable (S G : Type*) [Ring S] [AddCommGroup G] [Module S G]

theorem endTensorTower :
    IsScalarTower ℚ (TensorProduct ℤ ℚ S) (TensorProduct ℤ ℚ G) where
  smul_assoc q d x := by
    change endTensorAction S G (q • d) x = q • endTensorAction S G d x
    rw [map_smul]
    rfl

variable {S G} {P : Type*} [AddCommGroup P] [Module S P]

private theorem tensor_cancel_int {V : Type*} [AddCommGroup V] [Module ℚ V]
    (n : ℤ) (hn : n ≠ 0) {x y : V} (he : n • x = n • y) : x = y := by
  have hz : (n : ℚ) • (x - y) = 0 := by
    rw [Int.cast_smul_eq_zsmul, smul_sub, he, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn))

theorem rationalLift_endTensor_smul (h : G →+ P)
    (hh : ∀ s : S, ∀ x : G, h (s • x) = s • h x)
    (d : TensorProduct ℤ ℚ S) (x : TensorProduct ℤ ℚ G) :
    rationalLift ((rationalTensor P).comp h) (d • x) =
      d • rationalLift ((rationalTensor P).comp h) x := by
  obtain ⟨m, hm, y, hy⟩ := rationalTensor_denominator x
  obtain ⟨n, hn, s, hs⟩ := rationalTensor_denominator d
  apply tensor_cancel_int m hm
  rw [← map_zsmul, smul_comm m d, hy, smul_comm m d, ← map_zsmul, hy,
    rationalLift_apply, AddMonoidHom.comp_apply]
  apply tensor_cancel_int n hn
  rw [← map_zsmul, endTensor_zsmul d n s hs, endTensor_zsmul d n s hs,
    rationalLift_apply, AddMonoidHom.comp_apply, hh]

end Q484.Rank

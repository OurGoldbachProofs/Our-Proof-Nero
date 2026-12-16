import Q484.Signed.CMBound
import Q484.Signed.CMInverse

namespace Q484.Signed
universe u

/-- Lines 3893–3909. The signed transformation uses the same
nonzero normalization on both slopes in a block. -/
theorem cm_signed_bound {I F : Type*} {K L : Type u}
    [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (x : I × Bool → L)
    (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (t c d : I → K) (ht : ∀ i, t i ≠ 0) (hcd : ∀ i, c i ≠ d i) :
    let y := fun j : I × Bool => algebraMap K L (t j.1) *
      (x (j.1,false) + algebraMap K L (if j.2 then d j.1 else c j.1) * x (j.1,true))
    ∃ r : Option (I × Bool), AlgebraicIndependent K
      (fun j : {j : I × Bool // some j ≠ r} => y j.val) := by
  intro y
  apply cmBound hx hk
  intro i s
  have hd : t i * (t i * d i) - t i * c i * t i ≠ 0 := by
    rw [show t i * (t i * d i) - t i * c i * t i = t i ^ 2 * (d i - c i) by ring]
    exact mul_ne_zero (pow_ne_zero 2 (ht i)) (sub_ne_zero.mpr (hcd i).symm)
  have hi := cm_inverse (t i) (t i * c i) (t i) (t i * d i) hd
    (x (i,false)) (x (i,true)) (y (i,false)) (y (i,true))
    (by simp [y, map_mul, mul_add, mul_assoc])
    (by simp [y, map_mul, mul_add, mul_assoc]) s
  cases s <;> exact hi

end Q484.Signed

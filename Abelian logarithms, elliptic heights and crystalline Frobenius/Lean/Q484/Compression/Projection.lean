import Mathlib

namespace Q484.Compression

open Matrix Module

private theorem projection_rank_aux {K X Y : Type*} [Field K] [Fintype X] [Fintype Y]
    (i : (X → K) →ₗ[K] (Y → K)) (p : (Y → K) →ₗ[K] (X → K))
    (e : (Y → K) →ₗ[K] (Y → K)) (rightInv : ∀ x, p (i x) = x)
    (error : ∀ y, e y = i (p y) - y) :
    Module.finrank K (LinearMap.range e) = Fintype.card Y - Fintype.card X := by
  have onto : Function.Surjective p := fun x => ⟨i x, rightInv x⟩
  have image : LinearMap.range e = LinearMap.ker p := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, error, map_sub, rightInv, sub_self]
    · intro y hy
      rw [LinearMap.mem_ker] at hy
      refine ⟨-y, ?_⟩
      rw [error, map_neg, hy, neg_zero, map_zero, zero_sub, neg_neg]
  have h := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_pi,
    Module.finrank_pi] at h
  rw [image, ← h, Nat.add_sub_cancel_left]

set_option maxHeartbeats 800000 in
/-- Lines 713–716. The empty word costs exactly the number of padded states. -/
theorem rank_projection_sub_one {K X Y : Type*} [Field K] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (i : Matrix Y X K) (p : Matrix X Y K)
    (hp : p * i = 1) :
    (i * p - 1).rank = Fintype.card Y - Fintype.card X := by
  have rightInv (x : X → K) : p.mulVecLin (i.mulVecLin x) = x := by
    change p *ᵥ (i *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, hp, Matrix.one_mulVec]
  have error (y : Y → K) :
      (i * p - 1).mulVecLin y = i.mulVecLin (p.mulVecLin y) - y := by
    change (i * p - 1) *ᵥ y = i *ᵥ (p *ᵥ y) - y
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have result := projection_rank_aux (K := K) (X := X) (Y := Y)
    i.mulVecLin p.mulVecLin (i * p - 1).mulVecLin rightInv error
  unfold Matrix.rank
  exact result

end Q484.Compression


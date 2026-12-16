import Q484.Mixed.VectorPoints
import Q484.Mixed.LaurentCost

namespace Q484.Mixed
open scoped CategoryTheory.MonObj
open Q484.Geometry

variable {K F I : Type} [Field K] [Field F] [Algebra K F]
  {A : AbelianVariety K} (E : VectorExtension A) (T : Type)
  {N : ℕ} (R : E.points × Additive (T → Kˣ)) (Q : vectorPoints E T F)
  (label : (I → ZMod N) →+ vectorPoints E T F)

theorem vector_row_power (hQ : N • Q = vectorMarked E T R)
    (j : ℕ) (v : I → ZMod N) (i : T) :
    ((j • Q + label v).2.toMul i) ^ N =
      ((vectorMarked (L := F) E T R).2.toMul i) ^ j := by
  have hv : N • v = 0 := by
    funext a
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  have he : N • (j • Q + label v) = j • vectorMarked E T R := by
    have split : N • (j • Q + label v) = N • (j • Q) + N • label v :=
      smul_add N (j • Q) (label v)
    have swap : N • (j • Q) = j • (N • Q) := smul_comm N j Q
    rw [split, swap, hQ, ← map_nsmul label, hv, map_zero, add_zero]
  have ht : N • (j • Q + label v).2 = j • (vectorMarked (L := F) E T R).2 :=
    congrArg Prod.snd he
  have hx := congrArg Additive.toMul ht
  simpa using congrFun hx i

theorem vector_row_height [Fintype T] (hQ : N • Q = vectorMarked E T R)
    (hN : 0 < N) {j : ℕ} (hj : j ≤ N) (v : I → ZMod N)
    (w : AbsoluteValue F ℝ) (r : T → ℤ) {m : ℝ} (hr : ∀ i, |(r i : ℝ)| ≤ m) :
    |Real.log (w (∏ i, (((j • Q + label v).2.toMul i) : F) ^ r i))| ≤
      m * ∑ i, |Real.log (w (((vectorMarked (L := F) E T R).2.toMul i) : F))| :=
  laurent_log_linear_bound w _ _ r hN hj (vector_row_power E T R Q label hQ j v) hr

end Q484.Mixed




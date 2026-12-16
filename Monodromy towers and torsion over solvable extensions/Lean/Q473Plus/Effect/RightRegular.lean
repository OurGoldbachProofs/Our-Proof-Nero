import Q473Plus.Effect.RankDegree

namespace Q473Plus.Effect.CornerTransport

open Matrix MulOpposite

variable {R : Type*} [Ring R] {k : ℕ}

theorem decode_inj {e : R} (D : Coordinates e k) : Function.Injective D.decode :=
  Function.LeftInverse.injective (show Function.LeftInverse D.encode D.decode from D.roundtrip)

theorem action_product {e : R} (D : Coordinates e k) (b c : R) :
    D.action (c * b) = D.action b * D.action c := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec]
  apply decode_inj D
  rw [D.right, D.right, D.right, mul_assoc]

variable (D : Coordinates (1 : R) k)

def oppositeTrace : Rᵐᵒᵖ →+ ℤ where
  toFun z := (D.action z.unop).trace
  map_zero' := by
    have hz : D.action 0 = 0 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec]
      apply decode_inj D
      rw [D.right, mul_zero, map_zero]
    change (D.action 0).trace = 0
    rw [hz, Matrix.trace_zero]
  map_add' z w := by
    have hs : D.action (z.unop + w.unop) = D.action z.unop + D.action w.unop := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.add_mulVec]
      apply decode_inj D
      rw [D.right, map_add, D.right, D.right, mul_add]
    change (D.action (z.unop + w.unop)).trace = _
    rw [hs, Matrix.trace_add]

theorem oppositeTrace_cyclic (x y : Rᵐᵒᵖ) :
    oppositeTrace D (x * y) = oppositeTrace D (y * x) := by
  change (D.action (y.unop * x.unop)).trace = (D.action (x.unop * y.unop)).trace
  rw [action_product, action_product, Matrix.trace_mul_comm]

def basisElement (i : Fin k) : R := D.decode (Pi.single i 1)

theorem basis_sum (v : Fin k → ℤ) : D.decode v = ∑ i, v i • basisElement D i := by
  have h : ∑ i, v i • (Pi.single i (1 : ℤ) : Fin k → ℤ) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  unfold basisElement
  simp only [← map_zsmul, ← map_sum, h]

theorem basis_expansion (z : R) : ∃ v : Fin k → ℤ, z = ∑ i, v i • basisElement D i := by
  refine ⟨D.encode z, ?_⟩
  rw [← basis_sum, D.project, one_mul]

def regularCoefficients (j u i : Fin k) : ℤ := D.action (basisElement D j) u i

theorem regular_multiplication (j i : Fin k) :
    basisElement D i * basisElement D j = ∑ u, regularCoefficients D j u i • basisElement D u := by
  have hm : D.action (basisElement D j) *ᵥ Pi.single i 1 =
      fun u => regularCoefficients D j u i := by
    ext u
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, regularCoefficients]
  change D.decode (Pi.single i 1) * basisElement D j = _
  rw [← D.right, hm, basis_sum]

theorem regular_trace (j : Fin k) :
    oppositeTrace D (op (basisElement D j)) = ∑ i, regularCoefficients D j i i := by
  rfl

end Q473Plus.Effect.CornerTransport

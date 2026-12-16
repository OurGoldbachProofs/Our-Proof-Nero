import Q484.Height.WeierstrassAction

namespace Q484.Signed
open WeierstrassCurve.Affine Q484.Height

variable {K : Type*} [Field K] (E : WeierstrassCurve.Affine K)
  (L : Type*) [Field L] [Algebra K L] [DecidableEq L] [Algebra.IsIntegral K L]

theorem galoisPointStabilizer (P : Point (E.baseChange L)) :
    letI := weierstrassAction E L
    IsOpen (MulAction.stabilizer (L ≃ₐ[K] L) P : Set (L ≃ₐ[K] L)) := by
  letI := weierstrassAction E L
  cases P with
  | zero =>
    change IsOpen (MulAction.stabilizer (L ≃ₐ[K] L) (0 : Point (E.baseChange L)) :
      Set (L ≃ₐ[K] L))
    convert isOpen_univ (X := L ≃ₐ[K] L) using 1
    ext g
    simp [MulAction.mem_stabilizer_iff]
  | some x y h =>
    have he : (MulAction.stabilizer (L ≃ₐ[K] L) (Point.some x y h) : Set (L ≃ₐ[K] L)) =
        (MulAction.stabilizer (L ≃ₐ[K] L) x : Set (L ≃ₐ[K] L)) ∩
        (MulAction.stabilizer (L ≃ₐ[K] L) y : Set (L ≃ₐ[K] L)) := by
      ext g
      change Point.map (W' := E) g.toAlgHom (Point.some x y h) = Point.some x y h ↔
        g x = x ∧ g y = y
      rw [Point.map_some, Point.some.injEq] <;> rfl
    change IsOpen (MulAction.stabilizer (L ≃ₐ[K] L) (Point.some x y h) : Set (L ≃ₐ[K] L))
    rw [he]
    exact (stabilizer_isOpen_of_isIntegral (K := K) x).inter
      (stabilizer_isOpen_of_isIntegral (K := K) y)

theorem galoisPointContinuous [TopologicalSpace (Point (E.baseChange L))]
    [DiscreteTopology (Point (E.baseChange L))] :
    letI := weierstrassAction E L
    ContinuousSMul (L ≃ₐ[K] L) (Point (E.baseChange L)) := by
  letI := weierstrassAction E L
  exact continuousSMul_iff_stabilizer_isOpen.mpr (galoisPointStabilizer E L)

end Q484.Signed

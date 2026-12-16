import Q484.Signed.KummerRationalPlaces

namespace Q484.Signed
open WeierstrassCurve.Affine Q484.Height

variable (E : WeierstrassCurve.Affine ℚ) (v : RationalPlace)
  [DecidableEq (rationalLocalClosure v)]
local notation "L" => rationalLocalClosure v
local notation "BaseLoc" => rationalCompletion v

theorem localPointStabilizer (P : Point (E.baseChange L)) :
    letI := kummerLocalAction E (rationalLocalAction v)
    IsOpen (MulAction.stabilizer (L ≃ₐ[BaseLoc] L) P : Set (L ≃ₐ[BaseLoc] L)) := by
  letI := kummerLocalAction E (rationalLocalAction v)
  cases P with
  | zero =>
    change IsOpen (MulAction.stabilizer (L ≃ₐ[BaseLoc] L) (0 : Point (E.baseChange L)) :
      Set (L ≃ₐ[BaseLoc] L))
    convert isOpen_univ (X := L ≃ₐ[BaseLoc] L) using 1
    ext g
    simp only [MulAction.mem_stabilizer_iff,Set.mem_univ,iff_true]
    rfl
  | some x y h =>
    have he : (MulAction.stabilizer (L ≃ₐ[BaseLoc] L) (Point.some x y h) : Set (L ≃ₐ[BaseLoc] L)) =
        (MulAction.stabilizer (L ≃ₐ[BaseLoc] L) x : Set (L ≃ₐ[BaseLoc] L)) ∩
        (MulAction.stabilizer (L ≃ₐ[BaseLoc] L) y : Set (L ≃ₐ[BaseLoc] L)) := by
      ext g
      change Point.map (W' := E) (rationalLocalAction v g).toAlgHom (Point.some x y h) = Point.some x y h ↔
        g x = x ∧ g y = y
      rw [Point.map_some, Point.some.injEq] <;> rfl
    change IsOpen (MulAction.stabilizer (L ≃ₐ[BaseLoc] L) (Point.some x y h) : Set (L ≃ₐ[BaseLoc] L))
    rw [he]
    exact (stabilizer_isOpen_of_isIntegral (K := BaseLoc) x).inter
      (stabilizer_isOpen_of_isIntegral (K := BaseLoc) y)

theorem localPointContinuous [TopologicalSpace (Point (E.baseChange L))]
    [DiscreteTopology (Point (E.baseChange L))] :
    letI := kummerLocalAction E (rationalLocalAction v)
    ContinuousSMul (L ≃ₐ[BaseLoc] L) (Point (E.baseChange L)) := by
  letI := kummerLocalAction E (rationalLocalAction v)
  exact continuousSMul_iff_stabilizer_isOpen.mpr (localPointStabilizer E v)

end Q484.Signed

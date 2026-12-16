import Q473Plus.Effect.Frame
namespace Q473Plus.Effect.Coleman
open Q473.Polar Module
variable {X : Type*} [AddCommGroup X] [Module ℚ X] [FiniteDimensional ℚ X]

theorem det_lower (T : Module.End ℚ (X × X)) (A B D : Module.End ℚ X)
    (h : ∀ x : X × X, T x = (A x.1, B x.1 + D x.2)) :
    T.det = A.det * D.det := by
  classical
  let b := Module.Free.chooseBasis ℚ X
  have block : LinearMap.toMatrix (b.prod b) (b.prod b) T =
      Matrix.fromBlocks (LinearMap.toMatrix b b A) 0
        (LinearMap.toMatrix b b B) (LinearMap.toMatrix b b D) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix, h]
  rw [← LinearMap.det_toMatrix (b.prod b), block, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

theorem det_upper (T : Module.End ℚ (X × X)) (A B D : Module.End ℚ X)
    (h : ∀ x : X × X, T x = (A x.1 + B x.2, D x.2)) :
    T.det = A.det * D.det := by
  classical
  let b := Module.Free.chooseBasis ℚ X
  have block : LinearMap.toMatrix (b.prod b) (b.prod b) T =
      Matrix.fromBlocks (LinearMap.toMatrix b b A) (LinearMap.toMatrix b b B)
        0 (LinearMap.toMatrix b b D) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix, h]
  rw [← LinearMap.det_toMatrix (b.prod b), block, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

theorem det_mix (a c : ℤ) :
    (polarMix (X := X) a c).toRatLinearMap.det = 1 := by
  let id : Module.End ℚ X := LinearMap.id
  let U := ((LinearMap.fst ℚ X X + c • LinearMap.snd ℚ X X).prod (LinearMap.snd ℚ X X))
  let D := ((LinearMap.fst ℚ X X).prod (a • LinearMap.fst ℚ X X + LinearMap.snd ℚ X X))
  have hu := det_upper U id (c • id) id (fun _ => rfl)
  have hd := det_lower D id (a • id) id (fun _ => rfl)
  have he : (polarMix (X := X) a c).toRatLinearMap = D.comp U := by
    apply LinearMap.ext
    intro x
    change (x.1 + c • x.2, x.2 + a • (x.1 + c • x.2)) =
      (x.1 + c • x.2, a • (x.1 + c • x.2) + x.2)
    rw [add_comm x.2]
  rw [he, LinearMap.det_comp, hd, hu]
  simp [id]

end Q473Plus.Effect.Coleman

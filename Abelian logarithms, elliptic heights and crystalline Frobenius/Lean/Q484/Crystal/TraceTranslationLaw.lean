import Q484.Crystal.TracePointMap

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine
variable {L U : Type*} [Field L] [Field U] [Algebra L U] [DecidableEq L] [DecidableEq U]

theorem trace_map_coords (V : WeierstrassCurve L) (f : U →ₐ[L] U)
    (Q : (V.map (algebraMap L U)).toAffine.Point) (b : Bool) :
    affineCoords _ (tracePointMap V f Q) b = f (affineCoords _ Q b) := by
  cases Q with
  | zero => exact (map_zero f).symm
  | some x y hp =>
    obtain ⟨h,e⟩ := tracePointMap_some V f hp
    rw [e]
    cases b <;> rfl

theorem trace_translation_law (V : WeierstrassCurve L) (u v : U)
    (hp : (V.map (algebraMap L U)).toAffine.Nonsingular u v)
    (hu : Transcendental L u)
    (ext : ∀ f g : U →ₐ[L] U, f u = g u → f v = g v → f = g)
    (τ : V.toAffine.Point → U →ₐ[L] U)
    (action : ∀ P, ∀ b : Bool, τ P (if b then v else u) =
      affineCoords _ (Point.some u v hp + traceKernelPoint V U P) b) :
    τ 0 = AlgHom.id L U ∧ ∀ P Q, τ (P + Q) = (τ P).comp (τ Q) := by
  let A := Point.some u v hp
  have act (P : V.toAffine.Point) :
      tracePointMap V (τ P) A = A + traceKernelPoint V U P := by
    have h : A + traceKernelPoint V U P ≠ 0 := by
      intro he
      have ex : τ P u = affineCoords _ (A + traceKernelPoint V U P) false := action P false
      rw [he] at ex
      have en : u = 0 := (τ P).injective (ex.trans (map_zero (τ P)).symm)
      exact hu (en.symm ▸ isAlgebraic_zero)
    refine affineCoords_inj _ ?_ h ?_
    · obtain ⟨_,e⟩ := tracePointMap_some V (τ P) hp
      unfold A
      rw [e]
      intro hzero
      cases hzero
    · funext b
      rw [trace_map_coords]
      exact action P b
  constructor
  · have hz (b : Bool) : τ 0 (if b then v else u) = (if b then v else u) := by
      rw [action,show traceKernelPoint V U 0 = 0 from rfl,add_zero]
      rfl
    exact ext _ _ (hz false) (hz true)
  intro P Q
  have eq (b : Bool) :
      τ (P+Q) (if b then v else u) = τ P (τ Q (if b then v else u)) := by
    rw [action,action,← trace_map_coords,map_add,tracePointMap_fixed,
      traceKernelPoint_add,← add_assoc,act]
  exact ext _ _ (eq false) (eq true)

end Q484.Crystal


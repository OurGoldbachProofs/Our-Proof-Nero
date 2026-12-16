import Q484.Curve.SigmaSimpleProjection
import Q484.Curve.ExtendJacobian
import Q484.Curve.MixedJacobian
import Q484.Curve.DifferentialRing

namespace Q484.Curve
open CategoryTheory Q484.Geometry
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F : Type} [Field F] {g : ℕ} (A : AbelianVariety F)
    (C : A.parameters (Fin g)) (good : A.goodParameters C)

theorem simpleCoordinateMatrix_id :
    A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
      (C.pull (𝟙 A.variety) (MonObj.one_comp (X := fieldSource F) (𝟙 A.variety))) = 1 := by
  ext l k
  let v := A.trivialExtension.coordinateVector C (A.trivial_goodParameters C good) k
  have h := factorGermEval A A (𝟙 A.variety) C v l
  rw [factorDifferential_id, LinearMap.id_apply] at h
  refine h.symm.trans ?_
  have he := congrFun (A.trivialExtension.coordinateVector_spec C
    (A.trivial_goodParameters C good) k) l
  refine he.trans ?_
  simp [Pi.single_apply, Matrix.one_apply]

variable {I : Type} [Fintype I] (e : I → ℕ)
    (Jbase : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin g → F))
    (hchart : ∀ k i b l, Jbase (Pi.single k 1) i b l =
      (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
        (C.pull (𝟙 A.variety) (MonObj.one_comp (X := fieldSource F) (𝟙 A.variety)))) l k)
    {L E : Type*} [Field L] [Algebra F L] [AddCommGroup E] [Module L E]
    (trans : (Fin g → L) ≃ₗ[L] E)

include hchart in
theorem simpleJacobian_id (x : Fin g → L) (i : I) (b : Fin (e i)) :
    extendJacobian (fun _ => g) e Jbase trans (trans x) i b = x := by
  funext l
  rw [extendJacobian_apply (fun _ => g) e Jbase trans
    (fun _ _ => A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
      (C.pull (𝟙 A.variety) (MonObj.one_comp (X := fieldSource F) (𝟙 A.variety)))) hchart,
    simpleCoordinateMatrix_id A C good]
  simp [Matrix.one_apply]

include hchart in
theorem simpleJacobianProjection (n : I → ℕ) (σ : I → Type*) (a : (Σ i, σ i) → ℕ)
    (T : ∀ i, (Fin g → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (j : Σ i, σ i) (b : Fin (e j.1) × Fin (n j.1)) (x : Fin g → L) :
    stackedProjection n (fun _ => g) e σ a T (extendJacobian (fun _ => g) e Jbase trans)
      j b (trans x) =
    simpleProjectionL L (fun s => a ⟨j.1,s⟩) (T j.1) j.2 x b.2 := by
  change stackedCoordinates n (fun _ => g) σ a T j
    (extendJacobian (fun _ => g) e Jbase trans (trans x) j.1 b.1) b.2 = _
  rw [simpleJacobian_id A C good e Jbase hchart trans]
  rfl

end Q484.Curve

import Q484.Curve.InvariantRows
import Q484.Curve.StackedProjections

namespace Q484.Curve
open Module
open scoped Classical
noncomputable section

variable {F I V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (n d e : I → ℕ) (σ : I → Type*) [∀ i, Fintype (σ i)] (a : (Σ i, σ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (J : V ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F))

omit [∀ i, Fintype (σ i)] in
theorem stackedProjection_surjective (j : Σ i, σ i) (b : Fin (e j.1) × Fin (n j.1)) :
    Function.Surjective (stackedProjection n d e σ a T J j b) := by
  intro x
  let f : Fin (a j) → (Σ s : σ j.1, Fin (n j.1) × Fin (a ⟨j.1,s⟩)) := fun k => ⟨j.2,b.2,k⟩
  have hi : Function.Injective f := by
    intro i k h
    simpa [f] using h
  let w := Function.extend f x 0
  let v := (T j.1).symm w
  refine ⟨J.symm (Pi.single j.1 (Pi.single b.1 v)), ?_⟩
  funext p
  change stackedCoordinates n d σ a T j
    (J (J.symm (Pi.single j.1 (Pi.single b.1 v))) j.1 b.1) b.2 p = x p
  rw [J.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_same]
  have h := congrFun (LinearMap.toMatrix'_mulVec (T j.1).toLinearMap v) (f p)
  have he : T j.1 v (f p) = x p := by
    rw [show T j.1 v = w from (T j.1).apply_symm_apply w]
    exact hi.extend_apply x 0 p
  apply Eq.trans _ he
  simpa [stackedCoordinates, Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply, f] using h

end
end Q484.Curve


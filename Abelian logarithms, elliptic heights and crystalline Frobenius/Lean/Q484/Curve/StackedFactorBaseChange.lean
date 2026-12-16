import Q484.Curve.StackedExtendWedderburn
import Q484.Curve.StackedFactorAction
namespace Q484.Curve
open scoped TensorProduct Matrix
variable {F L I : Type*} [Field F] [Field L] [Algebra F L]
    [Algebra ℚ F] [Algebra ℚ L] [IsScalarTower ℚ F L]
    (n d : I → ℕ) (σ : I → Type*) [∀ i, Fintype (σ i)] (a : (Σ i, σ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    {D M : I → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra ℚ (D i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module (D i) (M i)]
    (localLog : ∀ i, M i →+ (Fin (d i) → L))
    (W : ∀ i, (F ⊗[ℚ] D i) ≃ₐ[F] (σ i → Matrix (Fin (n i)) (Fin (n i)) F))

theorem stackedFactorLog_baseChange
    (ρ : ∀ i, D i → Matrix (Fin (d i)) (Fin (d i)) F)
    (natural : ∀ i r x, localLog i (r • x) = (ρ i r).map (algebraMap F L) *ᵥ localLog i x)
    (intertwine : ∀ (j : Σ i, σ i) (r : D j.1) (p : Fin (a j)),
      (Matrix.of fun v k => T j.1 (Pi.single k 1) ⟨j.2,v,p⟩) * ρ j.1 r =
        W j.1 ((1 : F) ⊗ₜ[ℚ] r) j.2 * (Matrix.of fun v k => T j.1 (Pi.single k 1) ⟨j.2,v,p⟩))
    (j : Σ i, σ i) (r : D j.1) (x : M j.1) :
    stackedFactorLog n d σ a T localLog j (r • x) =
      stackedExtendWedderburn L (W j.1) ((1 : L) ⊗ₜ[ℚ] r) j.2 *
        stackedFactorLog n d σ a T localLog j x := by
  refine stackedFactorLog_equiv n d σ a T localLog
    (fun i => stackedExtendWedderburn L (W i)) ρ natural ?_ j r x
  intro k u p
  rw [stackedExtendWedderburn_one]
  have h := congrArg (fun B => Matrix.map B (algebraMap F L)) (intertwine k u p)
  rw [Matrix.map_mul,Matrix.map_mul] at h
  exact h

end Q484.Curve

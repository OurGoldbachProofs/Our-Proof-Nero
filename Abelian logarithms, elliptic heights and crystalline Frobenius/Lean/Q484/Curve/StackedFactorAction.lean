import Q484.Curve.StackedProjections
namespace Q484.Curve
open scoped TensorProduct Matrix
variable {F L I : Type*} [Field F] [Field L] [Algebra F L] [Algebra ℚ L]
    (n d : I → ℕ) (σ : I → Type*) (a : (Σ i, σ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    {D M : I → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra ℚ (D i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module (D i) (M i)]
    (localLog : ∀ i, M i →+ (Fin (d i) → L))
    (W : ∀ i, (L ⊗[ℚ] D i) ≃ₐ[L] (σ i → Matrix (Fin (n i)) (Fin (n i)) L))

theorem stackedFactorLog_equiv
    (ρ : ∀ i, D i → Matrix (Fin (d i)) (Fin (d i)) F)
    (natural : ∀ i r x, localLog i (r • x) = (ρ i r).map (algebraMap F L) *ᵥ localLog i x)
    (intertwine : ∀ (j : Σ i, σ i) (r : D j.1) (p : Fin (a j)),
      (Matrix.of fun v k => algebraMap F L (T j.1 (Pi.single k 1) ⟨j.2,v,p⟩)) *
        (ρ j.1 r).map (algebraMap F L) =
      W j.1 ((1 : L) ⊗ₜ[ℚ] r) j.2 *
        (Matrix.of fun v k => algebraMap F L (T j.1 (Pi.single k 1) ⟨j.2,v,p⟩)))
    (j : Σ i, σ i) (r : D j.1) (x : M j.1) :
    stackedFactorLog n d σ a T localLog j (r • x) =
      W j.1 ((1 : L) ⊗ₜ[ℚ] r) j.2 * stackedFactorLog n d σ a T localLog j x := by
  ext v p
  let B : Matrix (Fin (n j.1)) (Fin (d j.1)) L :=
    Matrix.of fun u k => algebraMap F L (T j.1 (Pi.single k 1) ⟨j.2,u,p⟩)
  change (B *ᵥ localLog j.1 (r • x)) v =
    (W j.1 ((1 : L) ⊗ₜ[ℚ] r) j.2 *ᵥ (B *ᵥ localLog j.1 x)) v
  rw [natural, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  exact congrArg (fun C => (C *ᵥ localLog j.1 x) v) (intertwine j r p)

end Q484.Curve

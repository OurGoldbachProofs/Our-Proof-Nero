import Q484.Curve.StackedWedderburn
import Q484.Curve.StackedRowsBasis

namespace Q484.Curve
open Module
open scoped TensorProduct Classical
noncomputable section
variable {L I G : Type*} [Field L] [Algebra ℚ L] [AddCommGroup G]
  (m n e : I → ℕ) (σ : I → Type*)
  {D M : I → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra ℚ (D i)]
  [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)] [∀ i, Module (D i) (M i)]
  [∀ i, IsScalarTower ℚ (D i) (M i)]
  (P : ∀ i, Basis (Fin (m i)) (D i) (M i))
  (W : ∀ i, (L ⊗[ℚ] D i) ≃ₐ[L] (σ i → Matrix (Fin (n i)) (Fin (n i)) L))
  (H : (L ⊗[ℤ] G) ≃ₗ[L] (∀ i, Fin (e i) → L ⊗[ℚ] M i))

set_option maxHeartbeats 1400000 in
theorem stackedRowsWedderburn [Finite (Σ i, σ i)]
    {E F : Type*} [Field F] [Algebra F L] [AddCommGroup E] [Module L E]
    (a : (Σ i, σ i) → ℕ)
    (R : ∀ j : Σ i, σ i, (Fin (e j.1) × Fin (n j.1)) → E →ₗ[L] (Fin (a j) → L))
    (sep : ∀ x y, (∀ j b, R j b x = R j b y) → x = y)
    (stack : ∀ j : Σ i, σ i, Matrix (Fin (m j.1 * n j.1)) (Fin (a j)) L)
    (log : G → E)
    (point : ∀ i, Fin (e i) → G → M i)
    (hH : ∀ x i c, H ((1 : L) ⊗ₜ[ℤ] x) i c = (1 : L) ⊗ₜ[ℚ] point i c x)
    (q : ∀ j : Σ i, σ i, M j.1 →+ Matrix (Fin (n j.1)) (Fin (a j)) L)
    (equiv : ∀ j d x, q j (d • x) = W j.1 ((1 : L) ⊗ₜ[ℚ] d) j.2 * q j x)
    (hs : ∀ j u v, stack j (finProdFinEquiv (u,v)) = q j (P j.1 u) v)
    (proj : ∀ x j b, R j b (log x) = q j (point j.1 b.1 x) b.2)
    (re : ∀ j : Σ i, σ i, (Fin (min (m j.1*n j.1) (a j)) ⊕
      Fin (a j - min (m j.1*n j.1) (a j))) ≃ Fin (a j))
    (generic : AlgebraicIndependent F (fun s : Σ j : Σ i, σ i, Fin (m j.1 * n j.1) × Fin (a j) =>
      stack s.1 s.2.1 s.2.2)) (y : E) :
    y ∈ Submodule.span L (Set.range log) ↔ ∀ j b,
      R j b y ∈ Submodule.span L (Set.range fun k : Fin (min (m j.1*n j.1) (a j)) =>
        stack j (Fin.castLE (min_le_left _ _) k)) := by
  let ρ (j : Σ i, σ i) : D j.1 →+* Matrix (Fin (n j.1)) (Fin (n j.1)) L :=
    (Pi.evalRingHom _ j.2).comp ((W j.1).toAlgHom.toRingHom.comp
      (Algebra.TensorProduct.includeRight : D j.1 →ₐ[ℚ] L ⊗[ℚ] D j.1).toRingHom)
  exact stackedRowsBasis (D := fun j : Σ i, σ i => D j.1) (M := fun j => M j.1)
    (fun j => m j.1) (fun j => n j.1) a (fun j => Fin (e j.1) × Fin (n j.1))
    R sep stack log (stackedWedderburn m n e σ P W H) (fun j => P j.1)
    ρ q equiv hs (fun j b => point j.1 b.1) (fun _ b => b.2) proj
    (stackedWedderburn_coeff m n e σ P W H point hH) re generic y

end
end Q484.Curve

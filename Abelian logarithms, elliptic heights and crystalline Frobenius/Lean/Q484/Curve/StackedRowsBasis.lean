import Q484.Curve.StackedRowsSplit

namespace Q484.Curve
open Module
open scoped TensorProduct

theorem leftBasisRows {D M L : Type*} [DivisionRing D] [AddCommGroup M] [Module D M]
    [Field L] {m n a : ℕ} (P : Basis (Fin m) D M)
    (ρ : D →+* Matrix (Fin n) (Fin n) L)
    (q : M →+ Matrix (Fin n) (Fin a) L)
    (equiv : ∀ d x, q (d • x) = ρ d * q x)
    (stack : Matrix (Fin (m*n)) (Fin a) L)
    (hs : ∀ u v, stack (finProdFinEquiv (u,v)) = q (P u) v)
    (x : M) (b : Fin n) (p : Fin a) :
    q x b p = ∑ u : Fin m, ∑ v : Fin n,
      ρ (P.repr x u) b v * stack (finProdFinEquiv (u,v)) p := by
  have h := congrArg q (P.sum_repr x)
  rw [map_sum] at h
  rw [← h]
  simp only [Matrix.sum_apply,equiv,Matrix.mul_apply,hs]

theorem stackedRowsBasis {ι G E L F : Type*} [Finite ι] [Field L] [Field F] [Algebra F L]
    [AddCommGroup G] [AddCommGroup E] [Module L E]
    (m n a : ι → ℕ) (B : ι → Type*)
    (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (sep : ∀ x y, (∀ j b, R j b x = R j b y) → x = y)
    (stack : ∀ j, Matrix (Fin (m j * n j)) (Fin (a j)) L)
    (log : G → E)
    (split : (L ⊗[ℤ] G) ≃ₗ[L] (∀ j, B j → Fin (m j * n j) → L))
    {D M : ι → Type*} [∀ j, DivisionRing (D j)] [∀ j, AddCommGroup (M j)] [∀ j, Module (D j) (M j)]
    (P : ∀ j, Basis (Fin (m j)) (D j) (M j))
    (ρ : ∀ j, D j →+* Matrix (Fin (n j)) (Fin (n j)) L)
    (q : ∀ j, M j →+ Matrix (Fin (n j)) (Fin (a j)) L)
    (equiv : ∀ j d x, q j (d • x) = ρ j d * q j x)
    (hs : ∀ j u v, stack j (finProdFinEquiv (u,v)) = q j (P j u) v)
    (point : ∀ j, B j → G → M j) (row : ∀ j, B j → Fin (n j))
    (proj : ∀ x j b, R j b (log x) = q j (point j b x) (row j b))
    (coeff : ∀ x j b u v, split ((1 : L) ⊗ₜ[ℤ] x) j b (finProdFinEquiv (u,v)) =
        ρ j ((P j).repr (point j b x) u) (row j b) v)
    (e : ∀ j, (Fin (min (m j*n j) (a j)) ⊕ Fin (a j - min (m j*n j) (a j))) ≃ Fin (a j))
    (generic : AlgebraicIndependent F (fun s : Σ j, Fin (m j * n j) × Fin (a j) =>
      stack s.1 s.2.1 s.2.2)) (y : E) :
    y ∈ Submodule.span L (Set.range log) ↔ ∀ j b,
      R j b y ∈ Submodule.span L (Set.range fun k : Fin (min (m j*n j) (a j)) =>
        stack j (Fin.castLE (min_le_left _ _) k)) := by
  refine stackedRowsSplit m n a B R sep stack log split ?_ e generic y
  intro x j b p
  simp only [proj,coeff]
  exact leftBasisRows (P j) (ρ j) (q j) (equiv j) (stack j) (hs j) _ _ _

end Q484.Curve

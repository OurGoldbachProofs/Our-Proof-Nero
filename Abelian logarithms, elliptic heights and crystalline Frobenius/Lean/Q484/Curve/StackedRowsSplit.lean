import Q484.Curve.StackedRows
import Q484.Curve.StackedGeneric

namespace Q484.Curve
open scoped TensorProduct
variable {ι L E G : Type*} [Field L] [AddCommGroup E] [Module L E] [AddCommGroup G]

theorem splitPointSpan {V : Type*} [AddCommGroup V] [Module L V]
    (split : (L ⊗[ℤ] G) ≃ₗ[L] V) :
    Submodule.span L (Set.range fun x : G => split ((1 : L) ⊗ₜ[ℤ] x)) = ⊤ := by
  apply top_unique
  intro v hv
  obtain ⟨z,rfl⟩ := split.surjective v
  clear hv
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul a x =>
    have h : a ⊗ₜ[ℤ] x = a • ((1 : L) ⊗ₜ[ℤ] x) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [h,map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,rfl⟩)

theorem stackedRowsSplit [Finite ι] {F : Type*} [Field F] [Algebra F L]
    (m n a : ι → ℕ) (B : ι → Type*)
    (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (sep : ∀ x y, (∀ j b, R j b x = R j b y) → x = y)
    (stack : ∀ j, Matrix (Fin (m j * n j)) (Fin (a j)) L)
    (log : G → E)
    (split : (L ⊗[ℤ] G) ≃ₗ[L] (∀ j, B j → Fin (m j * n j) → L))
    (action : ∀ x j b p, R j b (log x) p =
      ∑ u : Fin (m j), ∑ v : Fin (n j),
        split ((1 : L) ⊗ₜ[ℤ] x) j b (finProdFinEquiv (u,v)) * stack j (finProdFinEquiv (u,v)) p)
    (e : ∀ j, (Fin (min (m j*n j) (a j)) ⊕ Fin (a j - min (m j*n j) (a j))) ≃ Fin (a j))
    (generic : AlgebraicIndependent F (fun s : Σ j, Fin (m j * n j) × Fin (a j) =>
      stack s.1 s.2.1 s.2.2)) (y : E) :
    y ∈ Submodule.span L (Set.range log) ↔ ∀ j b,
      R j b y ∈ Submodule.span L (Set.range fun k : Fin (min (m j*n j) (a j)) =>
        stack j (Fin.castLE (min_le_left _ _) k)) := by
  refine stackedRows a (fun j => m j * n j) B R sep stack log (fun x => split ((1 : L) ⊗ₜ[ℤ] x)) (splitPointSpan split) ?_
    (fun j => min (m j*n j) (a j)) (fun _ => rfl) e
    (fun j => (stack j).submatrix (Fin.castLE (min_le_left _ _)) id)
    (fun _ _ => rfl) (stackedGenericMin m n a stack generic) y
  intro x j b
  ext p
  rw [action]
  change _ = (∑ k, split ((1 : L) ⊗ₜ[ℤ] x) j b k • stack j k) p
  rw [Finset.sum_apply,← Equiv.sum_comp (finProdFinEquiv : Fin (m j) × Fin (n j) ≃ Fin (m j * n j)),Fintype.sum_prod_type]
  simp

end Q484.Curve



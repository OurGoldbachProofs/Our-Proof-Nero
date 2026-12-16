import Mathlib

namespace Q484.Crystal

variable {R : Type*} [CommRing R]
  {M N : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
  [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]

def compatibleLevels (r : ∀ n, M (n+1) →ₗ[R] M n) : Submodule R (∀ n, M n) where
  carrier := {x | ∀ n, r n (x (n+1)) = x n}
  zero_mem' := fun n => map_zero (r n)
  add_mem' := by
    intro x y hx hy n
    exact (map_add (r n) _ _).trans (congrArg₂ (· + ·) (hx n) (hy n))
  smul_mem' := by
    intro a x hx n
    exact (map_smul (r n) a _).trans (congrArg (a • ·) (hx n))

/-- Passage from compatible finite-level linear comparisons to their
ordinary inverse limits. Scalars are restricted to the common base. -/
def levelComparison (r : ∀ n, M (n+1) →ₗ[R] M n) (s : ∀ n, N (n+1) →ₗ[R] N n)
    (e : ∀ n, M n ≃ₗ[R] N n)
    (he : ∀ n x, s n (e (n+1) x) = e n (r n x)) :
    compatibleLevels r ≃ₗ[R] compatibleLevels s where
  toFun x := ⟨fun n => e n (x.val n), fun n =>
    (he n _).trans (congrArg (e n) (x.property n))⟩
  invFun y := ⟨fun n => (e n).symm (y.val n), by
    intro n
    apply (e n).injective
    rw [← he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact y.property n⟩
  left_inv x := Subtype.ext (funext fun n => (e n).symm_apply_apply (x.val n))
  right_inv y := Subtype.ext (funext fun n => (e n).apply_symm_apply (y.val n))
  map_add' x y := Subtype.ext (funext fun n => map_add (e n) (x.val n) (y.val n))
  map_smul' a x := Subtype.ext (funext fun n => map_smul (e n) a (x.val n))

end Q484.Crystal

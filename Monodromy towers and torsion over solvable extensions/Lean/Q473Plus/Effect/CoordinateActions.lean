import Q473Plus.Effect.MinimaBranch

namespace Q473Plus.Effect.RankTables
open Matrix
variable {r k : ℕ} {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]

def basisAction (a : R) (E : L ≃+ (Fin r → ℤ)) : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun z => E (a • E.symm z)
      map_zero' := by simp
      map_add' := by intro x y; simp [smul_add] }

theorem coordinate_actions (b : Fin k → R) (E : L ≃+ (Fin r → ℤ)) :
    ∃ B : Actions k r, ∀ i x, E (b i • x) = B i *ᵥ E x := by
  refine ⟨fun i => LinearMap.toMatrix' (basisAction (b i) E),?_⟩
  intro i x
  rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  change E (b i • x) = E (b i • E.symm (E x))
  rw [E.symm_apply_apply]

end Q473Plus.Effect.RankTables

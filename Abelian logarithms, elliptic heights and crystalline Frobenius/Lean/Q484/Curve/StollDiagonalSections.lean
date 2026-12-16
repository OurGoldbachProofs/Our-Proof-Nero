import Q484.Curve.DiagonalForms
namespace Q484.Curve
open Module
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ}

def stollDiagonalPull (W : Submodule k F) (z : Fin n → F) (hz : ∀ i, z i ∈ W) :
    Module.Dual k (Fin n → k) →ₗ[k] W where
  toFun l := ⟨∑ i, l (Pi.single i 1) • z i,
    W.sum_mem fun i _ => W.smul_mem _ (hz i)⟩
  map_add' := by
    intro l r
    apply Subtype.ext
    simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro a l
    apply Subtype.ext
    simp [Finset.smul_sum,mul_smul]

def stollGenericSection (W : Submodule k F) (u : F) :
    W →ₗ[k] Module.Dual F (Derivation k F F) where
  toFun w :=
    { toFun := fun D => D u * w.val
      map_add' := by intro D E; simp [add_mul]
      map_smul' := by intro a D; simp [mul_assoc] }
  map_add' := by
    intro w v
    ext D
    simp [mul_add]
  map_smul' := by
    intro a w
    ext D
    simp [Algebra.smul_def]
    ring

theorem stollGenericSection_comp (W : Submodule k F) (u : F)
    (z : Fin n → F) (hz : ∀ i, z i ∈ W) :
    (stollGenericSection W u).comp (stollDiagonalPull W z hz) = diagonalForms u z := by
  apply LinearMap.ext
  intro l
  apply LinearMap.ext
  intro D
  rfl
end
end Q484.Curve

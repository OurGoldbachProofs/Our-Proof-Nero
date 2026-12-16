import Q484.Local.Shear
import Q484.Readout.Shear

namespace Q484.Readout
open Matrix
noncomputable section
variable {K ι : Type*} [Field K]

def blockColumns :
    (K × (ι → K) × (ι → ι → K)) ≃ₗ[K] (Unit ⊕ ι ⊕ (ι × ι) → K) where
  toFun p := blockCoordinates (p.1, p.2.1, fun ij : ι × ι => p.2.2 ij.2 ij.1)
  invFun y := (y (.inl ()), fun i => y (.inr (.inl i)),
    fun j i => y (.inr (.inr (i,j))))
  left_inv := by intro p; rfl
  right_inv := by
    intro y
    funext i
    rcases i with (_ | i | ij) <;> rfl
  map_add' := by
    intro p q
    funext i
    rcases i with (_ | i | ij) <;> rfl
  map_smul' := by
    intro a p
    funext i
    rcases i with (_ | i | ij) <;> rfl

theorem blockColumns_jetShear (z : ι → K) (p : K × (ι → K) × (ι → ι → K)) :
    blockColumns (Q484.Local.jetShear z p) = coordinateShear (-z) (blockColumns p) := by
  obtain ⟨x,v,S⟩ := p
  change blockColumns (x,v - x • z,S) = blockColumns (x,v + x • (-z),S)
  rw [smul_neg, sub_eq_add_neg]

variable [Fintype ι] [DecidableEq ι]

def periodDiagonal (τ : K) (U : Matrix ι ι K) :
    Matrix (Unit ⊕ ι ⊕ (ι × ι)) (Unit ⊕ ι ⊕ (ι × ι)) K :=
  let D : (K × (ι → K) × (ι → ι → K)) →ₗ[K] (K × (ι → K) × (ι → ι → K)) :=
    { toFun := fun p => (τ * p.1, U.mulVecLin p.2.1, fun j => U.mulVecLin (p.2.2 j))
      map_add' := by
        intro p q
        refine Prod.ext (mul_add _ _ _) (Prod.ext (map_add U.mulVecLin _ _) ?_)
        funext j
        exact map_add U.mulVecLin _ _
      map_smul' := by
        intro a p
        refine Prod.ext ?_ (Prod.ext (map_smul U.mulVecLin a _) ?_)
        · change τ * (a * p.1) = a * (τ * p.1)
          exact mul_left_comm _ _ _
        · funext j
          exact map_smul U.mulVecLin a _ }
  LinearMap.toMatrix' (blockColumns.toLinearMap.comp (D.comp blockColumns.symm.toLinearMap))

theorem periodDiagonal_apply (τ : K) (U : Matrix ι ι K) (x : K) (v : ι → K)
    (S : ι → ι → K) :
    periodDiagonal τ U *ᵥ blockColumns (x,v,S) =
      blockColumns (τ*x,U *ᵥ v,fun j => U *ᵥ S j) := by
  unfold periodDiagonal
  dsimp only
  rw [LinearMap.toMatrix'_mulVec]
  rfl

theorem blockColumns_jetPeriod (Ω : (ι → K) ≃ₗ[K] (ι → K))
    (p : K × (ι → K) × (ι → ι → K)) :
    blockColumns (Q484.Local.jetPeriod Ω p) =
      periodDiagonal 1 (LinearMap.toMatrix' Ω.toLinearMap) *ᵥ blockColumns p := by
  obtain ⟨x,v,S⟩ := p
  simp only [periodDiagonal_apply, one_mul, LinearMap.toMatrix'_mulVec]
  rfl

end
end Q484.Readout

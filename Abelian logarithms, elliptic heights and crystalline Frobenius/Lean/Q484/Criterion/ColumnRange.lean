import Q484.Tensor.Index
import Q484.Stopping.ActualIndex

namespace Q484.Criterion
open Matrix Q484.Stopping Q484.Tensor

variable {κ ι : Type} [Fintype ι]

def ColumnMap (N : ℕ) (A : Matrix κ ι ℤ) :
    (ι → ZMod N) →+ (κ → ZMod N) where
  toFun v := A.map (Int.castRingHom (ZMod N)) *ᵥ v
  map_zero' := Matrix.mulVec_zero _
  map_add' _ _ := Matrix.mulVec_add _ _ _

theorem columnMap_split [Fintype κ] [DecidableEq ι] (N : ℕ)
    (A : Matrix κ ι ℤ) (B : Matrix ι κ ℤ) (h : B * A = 1) :
    Function.LeftInverse (ColumnMap N B) (ColumnMap N A) := by
  intro v
  change B.map (Int.castRingHom (ZMod N)) *ᵥ
    (A.map (Int.castRingHom (ZMod N)) *ᵥ v) = v
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, h]
  simp

theorem columnMap_reduce (N : ℕ) (A : Matrix κ ι ℤ) (v : ι → ℤ) :
    ColumnMap N A (reduceIntegral N v) = reduceIntegral N (A *ᵥ v) := by
  funext i
  change (A.map (Int.castRingHom (ZMod N)) *ᵥ (fun j => (v j : ZMod N))) i =
    ((A *ᵥ v) i : ZMod N)
  simp [Matrix.mulVec, dotProduct]

theorem columnMap_range (N : ℕ) (A : Matrix κ ι ℤ) (L : Submodule ℤ (κ → ℤ))
    (hL : Submodule.span ℤ (Set.range A.col) = L) :
    (ColumnMap N A).range = L.toAddSubgroup.map (reduceIntegral N) := by
  classical
  rw [← hL, ← Matrix.range_mulVecLin]
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    choose z hz using fun j => ZMod.intCast_surjective (v j)
    have he : reduceIntegral N z = v := funext hz
    exact ⟨A *ᵥ z, ⟨z, rfl⟩, (columnMap_reduce N A z).symm.trans (congrArg (ColumnMap N A) he)⟩
  · rintro ⟨x, hx, rfl⟩
    change x ∈ LinearMap.range A.mulVecLin at hx
    obtain ⟨v,rfl⟩ := hx
    exact ⟨reduceIntegral N v, columnMap_reduce N A v⟩

theorem reducedColumnMap_range {b w : ℕ} (N : ℕ) (A : Matrix (Fin b) (Fin w) ℤ)
    (L : Submodule ℤ (Fin b → ℤ)) (hL : Submodule.span ℤ (Set.range A.col) = L) :
    (reducedColumnMap N A).range = L.toAddSubgroup.map (reduceIntegral N) :=
  columnMap_range N A L hL

end Q484.Criterion

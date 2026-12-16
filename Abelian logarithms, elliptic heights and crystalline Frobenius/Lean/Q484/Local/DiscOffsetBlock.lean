import Q484.Local.DiscCollapse
import Q484.Readout.ShiftBasis
import Q484.Division.ReceivingGrid

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Fin.CommRing
namespace Q484.Local
open Q484.Readout Q484.Division Q484.Geometry

variable {n l : ℕ} (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))

section
variable {F : Type} [CommRing F] (x : F) (v : Fin n → F)

@[simp] theorem discOffset_zero : discOffset h x v (h.symm (.inl ())) = 0 := by
  simp [discOffset]

theorem discOffset_block (j : Option (Fin n)) (u : Fin n) :
    discOffset h x v (shiftBlock h j u) = if j = none then x * v u else 0 := by
  change discOffset h x v (h.symm (.inr (j,u))) = _
  cases j <;> simp [discOffset]

theorem discOffset_block_eq (j : Option (Fin n)) :
    (fun u => discOffset h x v (shiftBlock h j u)) =
      if j = none then (fun u => x * v u) else 0 := by
  funext u
  cases j <;> simp [discOffset_block]

end

variable {K D L : Type} [Field K] [Field D] [Field L] [Algebra K D] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {N : ℕ} [NeZero N]
    (Q : E.ambientPoints D) (label : (Fin n → ZMod N) →+ E.ambientPoints D)
    (σ : D →ₐ[K] L) (x y : FullGrid (Fin n) N) (a : L) (v : Fin n → L)
    (ep : (Fin n → L) → E.ambientPoints L)

theorem discOffset_receiving
    (base : ∀ j, receivingPoints E σ (gridBlock Q label x j) =
      receivingPoints E σ (gridBlock 0 label y j) +
        ep (fun u => discOffset h a v (shiftBlock h j u)))
    (ξ : Fin l → L)
    (add : ∀ j, ep (fun u => ξ (shiftBlock h j u) + discOffset h a v (shiftBlock h j u)) =
      ep (fun u => ξ (shiftBlock h j u)) +
        ep (fun u => discOffset h a v (shiftBlock h j u))) (j : Option (Fin n)) :
    receivingPoints E σ (gridBlock Q label x j) + ep (fun u => ξ (shiftBlock h j u)) =
      receivingPoints E σ (gridBlock 0 label y j) +
        ep (fun u => (ξ + discOffset h a v) (shiftBlock h j u)) := by
  simp only [Pi.add_apply, base j, add j]
  abel

theorem discOffset_marked
    (zero : ep 0 = 0)
    (marked : receivingPoints E σ (gridBlock Q label x none) =
      receivingPoints E σ (gridBlock 0 label y none) + ep (fun u => a * v u))
    (fixed : ∀ c, x.2.2 c = y.2.2 c) (j : Option (Fin n)) :
    receivingPoints E σ (gridBlock Q label x j) =
      receivingPoints E σ (gridBlock 0 label y j) +
        ep (fun u => discOffset h a v (shiftBlock h j u)) := by
  rw [discOffset_block_eq]
  cases j with
  | none => exact marked
  | some c =>
    simp only [reduceCtorEq, ↓reduceIte, zero, add_zero]
    change receivingPoints E σ (label (x.2.2 c)) = receivingPoints E σ (label (y.2.2 c))
    rw [fixed c]

end Q484.Local

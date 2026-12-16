import Q484.Criterion.Shear

/-! Q484_Heights_Frobenius.tex, lines 1307–1324. Transport the product
shear to the coordinates used by the polynomial and tensor constructions. -/
namespace Q484.Readout

open scoped Matrix

variable {K ι : Type*} [Field K]

def blockCoordinates :
    (K × (ι → K) × (ι × ι → K)) ≃ₗ[K] (Unit ⊕ ι ⊕ (ι × ι) → K) where
  toFun p := Sum.elim (fun _ => p.1) (Sum.elim p.2.1 p.2.2)
  invFun y := (y (.inl ()), fun i => y (.inr (.inl i)), fun ij => y (.inr (.inr ij)))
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

def coordinateShear (u : ι → K) :
    (Unit ⊕ ι ⊕ (ι × ι) → K) ≃ₗ[K] (Unit ⊕ ι ⊕ (ι × ι) → K) :=
  blockCoordinates.symm.trans ((Q484.Criterion.shear u).trans blockCoordinates)

theorem coordinateShear_apply (u : ι → K) (x : K) (v : ι → K) (S : ι × ι → K) :
    coordinateShear u (blockCoordinates (x, v, S)) =
      blockCoordinates (x, v + x • u, S) := rfl

variable [Fintype ι]

noncomputable def periodVector (τ : K) (U : Matrix ι ι K) (z : ι → K) :
    Unit ⊕ ι ⊕ (ι × ι) → K :=
  Sum.elim (fun _ : Unit => τ) (Sum.elim (-(U *ᵥ z)) (fun ij => U ij.1 ij.2))

theorem coordinateShear_periodVector (τ : K) (hτ : τ ≠ 0)
    (U : Matrix ι ι K) (b z : ι → K) :
    coordinateShear (τ⁻¹ • (U *ᵥ (b - z))) (periodVector τ U b) =
      periodVector τ U z := by
  exact congrArg (blockCoordinates (K := K) (ι := ι))
    (Q484.Criterion.shear_orbit U.mulVecLin τ hτ b z (fun ij : ι × ι => U ij.1 ij.2))

end Q484.Readout

import Q484.Spectral.NetworkProduct

namespace Q484.Spectral
noncomputable section
open scoped Classical

def twoSites (D : Bool → Type*) : (D false × D true) ≃ (∀ i, D i) where
  toFun p := fun i => Bool.rec p.1 p.2 i
  invFun x := (x false, x true)
  left_inv _ := rfl
  right_inv x := by funext i; cases i <;> rfl

variable {C H X Y : Type} [Fintype C] [Fintype H]

abbrev adjacentBasis (C H : Type) : Bool → Bool → Type
  | _, false => C
  | false, true => Bool × H
  | true, true => H

instance adjacentFinite : ∀ j i, Fintype (adjacentBasis C H j i)
  | false, false => inferInstanceAs (Fintype C)
  | true, false => inferInstanceAs (Fintype C)
  | false, true => inferInstanceAs (Fintype (Bool × H))
  | true, true => inferInstanceAs (Fintype H)

abbrev adjacentOut : Bool → Type
  | false => Unit
  | true => Bool

def adjacentMaps (C H : Type) :
    ∀ i, Matrix (adjacentOut i) (∀ j, adjacentBasis C H j i) ℂ
  | false => fun _ y => if y false = y true then 1 else 0
  | true => fun b y => if y false = (b, y true) then 1 else 0

def adjacentFactors (L : Bool → Matrix (C × H) X ℂ) (R : Matrix Y (C × H) ℂ)
    (x : X) (y : Y) : ∀ j, (∀ i, adjacentBasis C H j i) → ℂ
  | false => fun z => L (z true).1 (z false, (z true).2) x
  | true => fun z => R y (z false, z true)

/-- The horizontal projection identifies the C wires. The station identifies
the H wires and retains precisely its emitted bit. The resulting transfer
matrix is the ordered product for the two consecutive segments. -/
theorem adjacentNetwork (L : Bool → Matrix (C × H) X ℂ) (R : Matrix Y (C × H) ℂ)
    (x : X) (y : Y) (out : ∀ i, adjacentOut i) :
    contractSites (adjacentMaps C H) (siteProduct (adjacentFactors L R x y)) out =
      (R * L (out true)) y x := by
  unfold contractSites
  letI fibreFinite : ∀ i, Fintype (∀ j, adjacentBasis C H j i) := fun _ => inferInstance
  letI : DecidableEq Bool := fun a b => Classical.propDecidable (a = b)
  let eqv : ((C × H) × (C × (Bool × H))) ≃
      (∀ i, ∀ j, adjacentBasis C H j i) :=
    { toFun := fun p => twoSites (fun i => ∀ j, adjacentBasis C H j i)
        (twoSites (fun j => adjacentBasis C H j false) (p.2.1, p.1.1),
         twoSites (fun j => adjacentBasis C H j true) (p.2.2, p.1.2))
      invFun := fun z => ((z false true, z true true), (z false false, z true false))
      left_inv := fun _ => rfl
      right_inv := by intro z; funext i j; cases i <;> cases j <;> rfl }
  rw [Matrix.mul_apply]
  refine (eqv.sum_comp (fun z : ∀ i, ∀ j, adjacentBasis C H j i => (∏ i, adjacentMaps C H i (out i) (z i)) *
    siteProduct (adjacentFactors L R x y) z)).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [siteProduct, Fintype.prod_bool]
  simp [adjacentMaps, adjacentFactors, eqv, twoSites]
  rw [Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single (out true, p.2)]
    · simp
    · intro q _ hq
      simp [hq]
    · simp
  · intro c _ hc
    exact Finset.sum_eq_zero fun _ _ => by simp [hc]
  · simp

end
end Q484.Spectral

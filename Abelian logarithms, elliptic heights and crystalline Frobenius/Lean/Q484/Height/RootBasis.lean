import Q484.Height.VectorTorsion

namespace Q484.Height

def killedUnitsRoots (N : ℕ) (L : Type*) [Field L] :
    killedBy N (Additive Lˣ) ≃+ Additive (rootsOfUnity N L) where
  toFun x := Additive.ofMul ⟨x.val.toMul, x.property⟩
  invFun y := ⟨Additive.ofMul y.toMul.val, y.toMul.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- A primitive root provides coordinates on the torsion of the torus. -/
noncomputable def rootBasis (N : ℕ) [NeZero N] (L : Type*) [Field L]
    [CharZero L] [IsAlgClosed L] :
    killedBy N (Additive Lˣ) ≃+ ZMod N := by
  letI : NeZero (N : L) := ⟨by exact_mod_cast NeZero.ne N⟩
  have h := (HasEnoughRootsOfUnity.exists_isPrimitiveRoot L N).choose_spec
  have hu := h.isUnit_unit (NeZero.ne N)
  refine (killedUnitsRoots N L).trans ?_
  rw [← hu.zpowers_eq]
  exact hu.zmodEquivZPowers.symm

end Q484.Height

import Q484.Readout.ShiftDual

namespace Q484.JointCrystal
open Q484.Readout
noncomputable section

variable {d N : ℕ} (M : Matrix (Fin d) (Fin d) (ZMod N)) (hM : IsUnit M)
    (κ : (ZMod N)ˣ)

def curveBoxTransport : (Fin d → ZMod N) ≃+ (Fin d → ZMod N) where
  toFun := M.mulVec
  invFun := (↑(hM.unit⁻¹) : Matrix (Fin d) (Fin d) (ZMod N)).mulVec
  left_inv x := by
    rw [Matrix.mulVec_mulVec, show (↑(hM.unit⁻¹) : Matrix (Fin d) (Fin d) (ZMod N)) * M = 1
      from hM.unit.inv_val, Matrix.one_mulVec]
  right_inv x := by
    rw [Matrix.mulVec_mulVec, show M * (↑(hM.unit⁻¹) : Matrix (Fin d) (Fin d) (ZMod N)) = 1
      from hM.unit.val_inv, Matrix.one_mulVec]
  map_add' := Matrix.mulVec_add M

theorem curveBoxTransport_apply (x : Fin d → ZMod N) :
    curveBoxTransport M hM x = M.mulVec x := rfl

def curveBoxDual (x : Multiplicative (Fin d → ZMod N)) : Fin d → ZMod N :=
  dualShift (curveBoxTransport M hM) κ x.toAdd

theorem curveBoxDual_bijective : Function.Bijective (curveBoxDual M hM κ) := by
  constructor
  · intro x y h
    exact Multiplicative.toAdd.injective ((dualShift (curveBoxTransport M hM) κ).injective h)
  · intro y
    obtain ⟨x,hx⟩ := (dualShift (curveBoxTransport M hM) κ).surjective y
    exact ⟨Multiplicative.ofAdd x,hx⟩

theorem curveBoxDual_mul (x y : Multiplicative (Fin d → ZMod N)) :
    curveBoxDual M hM κ (x * y) = curveBoxDual M hM κ x + curveBoxDual M hM κ y :=
  map_add (dualShift (curveBoxTransport M hM) κ) x.toAdd y.toAdd

theorem curveBoxDual_matrix (x : Multiplicative (Fin d → ZMod N)) (j : Fin d) :
    ∑ i, curveBoxDual M hM κ x i * M i j = κ.val * x.toAdd j := by
  have he := dualShift_pair (curveBoxTransport M hM) κ x.toAdd (Pi.single j 1)
  rw [curveBoxTransport_apply, Matrix.mulVec_single_one] at he
  exact he.trans (by simp [Pi.single_apply])

end
end Q484.JointCrystal

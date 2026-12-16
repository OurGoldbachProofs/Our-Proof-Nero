import Q484.Readout.ShiftQ

namespace Q484.Readout
noncomputable section

variable {d N : ℕ} (T : (Fin d → ZMod N) ≃+ (Fin d → ZMod N)) (κ : (ZMod N)ˣ)

private def dualRow (x : Fin d → ZMod N) (i : Fin d) : ZMod N :=
  κ.val * ∑ j, x j * T.symm (Pi.single i 1) j

private theorem dualRow_pair (x y : Fin d → ZMod N) :
    ∑ i, dualRow T κ x i * T y i = κ.val * ∑ i, x i * y i := by
  have hexp : (∑ i, T y i • (Pi.single i (1 : ZMod N) : Fin d → ZMod N)) = T y := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hsmul (a : ZMod N) (v : Fin d → ZMod N) :
      T.symm (a • v) = a • T.symm v :=
    (T.symm.toAddMonoidHom.toZModLinearMap N).map_smul a v
  have hy := congrArg T.symm hexp
  rw [map_sum, T.symm_apply_apply] at hy
  simp only [hsmul] at hy
  unfold dualRow
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := congrFun hy j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
  rw [← hj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem dualRow_inv (x : Fin d → ZMod N) :
    dualRow T.symm κ⁻¹ (dualRow T κ x) = x := by
  have hp (y : Fin d → ZMod N) :
      ∑ i, dualRow T.symm κ⁻¹ (dualRow T κ x) i * y i = ∑ i, x i * y i := by
    have hh := dualRow_pair T.symm κ⁻¹ (dualRow T κ x) (T y)
    rw [T.symm_apply_apply, dualRow_pair, ← mul_assoc] at hh
    simpa using hh
  funext i
  simpa [Pi.single_apply] using hp (Pi.single i 1)

def dualShift : (Fin d → ZMod N) ≃+ (Fin d → ZMod N) where
  toFun := dualRow T κ
  invFun := dualRow T.symm κ⁻¹
  left_inv := dualRow_inv T κ
  right_inv x := by simpa using dualRow_inv T.symm κ⁻¹ x
  map_add' x y := by
    funext i
    simp only [dualRow, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem dualShift_pair (x y : Fin d → ZMod N) :
    ∑ i, dualShift T κ x i * T y i = κ.val * ∑ i, x i * y i :=
  dualRow_pair T κ x y

end
end Q484.Readout

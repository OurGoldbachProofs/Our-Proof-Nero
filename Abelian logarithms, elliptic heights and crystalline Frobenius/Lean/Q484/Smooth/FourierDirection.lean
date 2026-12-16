import Q484.FourierCut.GridPhysical

namespace Q484.Smooth
open Q484.Readout Q484.Main Q484.FourierCut Q484.Stopping Matrix
noncomputable section
set_option maxHeartbeats 1800000

variable {n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (u : V)

local notation "τ₀" => (2 * (Real.pi : ℂ) * Complex.I)
local notation "D₀" => Fintype.card (Fin 1 × Letter (Fin n))

private theorem direction_row (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (z : Fin d → ℂ) (w : Fin d) :
    (∑ j, z j • symbolDirections (shiftBasisMatrix h e t u) j) w =
      (-z (h.symm (.inl ())) * shiftBasisDelta h e t u w +
        ∑ a, shiftBasisForm h e t w a (fun i => z (Readout.shiftBlock h a i))) / τ₀ := by
  have ht := target_character h e t u z w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, symbolDirections,
    ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  refine Eq.trans ?_ ht
  change _ = ∑ j, shiftBasisMatrix h e t u j w * z j
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem direction_block (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (z : Fin d → ℂ) (a : Option (Fin n)) :
    (fun i => (∑ j, z j • symbolDirections (shiftBasisMatrix h e t u) j)
      (Readout.shiftBlock h a i)) =
      (e.trans t).symm (fun i => z (Readout.shiftBlock h a i)) -
        (if a = none then z (h.symm (.inl ())) • (e.trans t).symm (t u) else 0) := by
  funext i
  have he : h (Readout.shiftBlock h a i) = .inr (a, i) := h.apply_symm_apply _
  have ht : τ₀ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hf (b : Option (Fin n)) (x : Fin n → ℂ) :
      shiftBasisForm h e t (Readout.shiftBlock h a i) b x =
        if a = b then τ₀ * (e.trans t).symm x i else 0 := by
    by_cases hab : a = b
    · subst b
      simp [shiftBasisForm, periodForm, LinearMap.sum_apply, shiftBaseFreq, he]
    · simp [shiftBasisForm, periodForm, LinearMap.sum_apply, shiftBaseFreq, he, hab]
  have hd : shiftBasisDelta h e t u (Readout.shiftBlock h a i) =
      shiftBasisForm h e t (Readout.shiftBlock h a i) none (t u) := by
    simp [shiftBasisDelta, periodDelta, shiftBasisForm, shiftBaseMark, he]
  rw [direction_row, hd, hf]
  simp only [hf, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [div_eq_iff ht]
  by_cases ha : a = none <;> simp [ha] <;> ring

theorem fourierDirection_mark (z : Fin D₀ → ℂ) :
    (∑ j, z j • symbolDirections (shiftBasisMatrix (flattenShift n) e t u) j)
      (Fintype.equivFin (Fin 1 × Letter (Fin n)) (0, .inl ())) =
      z ((flattenShift n).symm (.inl ())) := by
  have ht : τ₀ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  change (∑ j, z j • symbolDirections (shiftBasisMatrix (flattenShift n) e t u) j)
    ((flattenShift n).symm (.inl ())) = _
  rw [direction_row, div_eq_iff ht]
  simp [shiftBasisDelta, periodDelta, shiftBasisForm, periodForm, shiftBaseFreq,
    shiftBaseMark]

theorem fourierDirection_lift (z : Fin D₀ → ℂ) (a : Option (Fin n)) :
    gridComplexLift e t u (0 : Fin 1) a
      (∑ j, z j • symbolDirections (shiftBasisMatrix (flattenShift n) e t u) j) =
      (fun i => z (Readout.shiftBlock (flattenShift n) a i)) := by
  let v := ∑ j, z j • symbolDirections (shiftBasisMatrix (flattenShift n) e t u) j
  cases a with
  | none =>
    rw [gridComplexLift_none, fourierDirection_mark, periodMatrix_apply]
    change _ + (e.trans t) (fun i => v (Readout.shiftBlock (flattenShift n) none i)) = _
    unfold v
    rw [direction_block, if_pos rfl, map_sub, map_smul,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    abel
  | some a =>
    rw [gridComplexLift_some, periodMatrix_apply]
    change (e.trans t) (fun i => v (Readout.shiftBlock (flattenShift n) (some a) i)) = _
    unfold v
    rw [direction_block, if_neg (by simp : some a ≠ none), sub_zero,
      LinearEquiv.apply_symm_apply]

end
end Q484.Smooth

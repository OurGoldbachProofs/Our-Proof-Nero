import Q484.MovingCompare.Spaces

namespace Q484.ThetaPlace
open Q484.MovingCompare Q484.Stopping Q484.Tensor
open scoped Classical
noncomputable section

def satisfies (θ : ℝ) {d k N : ℕ} (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
    (D η : ℝ) (W : Submodule ℚ ((Fin k → Fin d) → ℚ)) : Prop :=
  ∃ w : ℕ, 0 < w ∧ ∃ v : Module.Basis (Fin w) ℤ (lattice W),
    D ^ (η + (1+θ) * exponent d k * k * w) * (∏ i, ‖(v i).val‖) ≤
      ((S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index : ℝ)

theorem satisfiesRescale {θ D η : ℝ} {d k N : ℕ}
    {S : AddSubgroup ((Fin k → Fin d) → ZMod N)}
    {W : Submodule ℚ ((Fin k → Fin d) → ℚ)}
    (ht : 0 < θ) (ht1 : θ < 1) (hD : 1 ≤ D) (hη : 0 < η)
    (hw : satisfies θ S D η W) :
    Q484.MovingCompare.satisfies S (D^((1+θ)/2)) η W := by
  obtain ⟨w,hw,v,hv⟩ := hw
  refine ⟨w,hw,v,le_trans ?_ hv⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Real.rpow_mul (zero_le_one.trans hD)]
  apply Real.rpow_le_rpow_of_exponent_le hD
  linarith only [mul_lt_mul_of_pos_right ht1 hη]

end
end Q484.ThetaPlace

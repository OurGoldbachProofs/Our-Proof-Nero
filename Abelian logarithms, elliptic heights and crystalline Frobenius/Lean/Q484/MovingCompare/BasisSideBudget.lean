
import Q484.MovingCompare.Comparison
import Q484.Tensor.CoordinateGain

namespace Q484.MovingCompare
open Q484.Tensor Q484.Stopping Real
open scoped Classical

theorem basisSideBudget {d k N : ℕ} {S : AddSubgroup ((Fin k → Fin d) → ZMod N)}
    {D η : ℝ} {W : Submodule ℚ ((Fin k → Fin d) → ℚ)}
    (hD : 1 ≤ D) (hη : 0 ≤ η) (h : satisfies S D η W) :
    let idx := ((S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index : ℝ)
    ∃ w : ℕ, 0 < w ∧ ∃ v : Module.Basis (Fin w) ℤ (lattice W),
      D ^ (η + 2 * exponent d k * k * w) * (∏ i, ‖(v i).val‖) ≤ idx ∧
      let q := sideMultiplier (fun j => ‖(v j).val‖) D (2 * exponent d k * k) η
      (∀ i, 0 < q i) ∧ ((∏ i, q i : ℕ) : ℝ) / idx ≤
        (2 : ℝ)^w * exp (-(η/2 * log D)) := by
  intro idx
  obtain ⟨w,hw,v,hbudget⟩ := h
  let e := Fintype.equivFin (Fin k → Fin d)
  let x := fun i : Fin w => fun j => (v i).val (e.symm j)
  have hn (i : Fin w) : ‖x i‖ = ‖(v i).val‖ := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        fun j => norm_le_pi_norm (v i).val (e.symm j)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro j
      simpa [x] using norm_le_pi_norm (x i) (e j)
  have hx (i : Fin w) : x i ≠ 0 := by
    intro hz
    apply v.ne_zero i
    apply Subtype.ext
    funext j
    simpa [x] using congrFun hz (e j)
  have hidx : 0 < idx := by
    refine lt_of_lt_of_le ?_ hbudget
    exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hD) _)
      (Finset.prod_pos fun i _ => by rw [← hn]; exact norm_pos_iff.mpr (hx i))

  refine ⟨w,hw,v,hbudget,?_⟩
  have ht : 0 ≤ 2 * exponent d k * k := by unfold exponent; positivity
  have hd : 0 < (S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index :=
    Nat.cast_pos.mp hidx
  have hv := coordinate_side_budget x hw hx hD ht hη hd (by simpa only [hn] using hbudget)
  simpa only [hn,idx] using hv

end Q484.MovingCompare

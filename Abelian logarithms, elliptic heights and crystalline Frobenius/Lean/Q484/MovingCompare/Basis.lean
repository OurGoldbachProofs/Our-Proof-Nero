import Q484.MovingCompare.Gain
import Q484.Tensor.Lattice

namespace Q484.MovingCompare
open Q484.Tensor Q484.Stopping Finset

theorem basis_bound {d k N m : ℕ} {S : AddSubgroup ((Fin k → Fin d) → ZMod N)}
    {D η : ℝ} {W : Submodule ℚ ((Fin k → Fin d) → ℚ)}
    (hm : 0 < m) (hS : S.index = m) (hD : 1 ≤ D) (hη : 0 ≤ η)
    (h : satisfies S D η W) :
    ∃ w : ℕ, 0 < w ∧ ∃ v : Module.Basis (Fin w) ℤ (lattice W),
      D ^ (η + 2 * exponent d k * k * w) * (∏ i, ‖(v i).val‖) ≤
        ((S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index : ℝ) ∧
      ∀ i, ‖(v i).val‖ ≤ (m : ℝ) := by
  obtain ⟨w, hw, v, hb⟩ := h
  refine ⟨w, hw, v, hb, fun i => ?_⟩
  have hone (j : Fin w) : 1 ≤ ‖(v j).val‖ := by
    let e := Fintype.equivFin (Fin k → Fin d)
    let x := fun r => (v j).val (e.symm r)
    have hx : x ≠ 0 := by
      intro hz
      apply v.ne_zero j
      apply Subtype.ext
      funext l
      simpa [x] using congrFun hz (e l)
    exact (integral_side_norm_ge_one x hx).trans
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun r =>
        norm_le_pi_norm (v j).val (e.symm r))
  have hp : ‖(v i).val‖ ≤ ∏ j, ‖(v j).val‖ := by
    rw [← Finset.mul_prod_erase _ (fun j => ‖(v j).val‖) (mem_univ i)]
    exact le_mul_of_one_le_right (norm_nonneg _) (Finset.one_le_prod₀ fun j _ => hone j)
  have hexp : 0 ≤ η + 2 * exponent d k * k * w := by unfold exponent; positivity
  have hi := sublatticeIndexBound (reduceIntegral N) (lattice W).toAddSubgroup S hm hS
  refine hp.trans (le_trans ?_ (hb.trans (by exact_mod_cast hi)))
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.one_le_rpow hD hexp)

end Q484.MovingCompare


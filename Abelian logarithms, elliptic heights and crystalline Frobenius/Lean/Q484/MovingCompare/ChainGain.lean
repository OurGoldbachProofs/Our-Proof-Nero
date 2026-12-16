import Q484.MovingCompare.Spaces
import Q484.Tensor.Gain

namespace Q484.MovingCompare
open Q484.Tensor Q484.Stopping

theorem gain_same_basis {d k N : ℕ} {S : AddSubgroup ((Fin k → Fin d) → ZMod N)}
    {D η : ℝ} {W : Submodule ℚ ((Fin k → Fin d) → ℚ)}
    (hD : 1 ≤ D) (hη : 0 ≤ η) {w : ℕ} (hw : 0 < w)
    (v : Module.Basis (Fin w) ℤ (lattice W))
    (hb : D ^ (η + 2 * exponent d k * k * w) * (∏ i, ‖(v i).val‖) ≤
        ((S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index : ℝ)) :
    let idx := ((S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index : ℝ)
    let Q := ((∏ i, sideMultiplier (fun j => ‖(v j).val‖)
        D (2 * exponent d k * k) η i : ℕ) : ℝ)
    ∀ n : ℕ, (n : ℝ) * (η / 2 * Real.log D - w) ≤ Real.log ((⌈idx / Q⌉₊ : ℝ)^n) ∧
        0 < Q ∧ Real.log (Q / idx) ≤ -(η / 2 * Real.log D - w) := by
  intro idx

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
    refine lt_of_lt_of_le ?_ hb
    exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hD) _)
      (Finset.prod_pos fun i _ => by rw [← hn]; exact norm_pos_iff.mpr (hx i))

  intro Q n
  have ht : 0 ≤ 2 * exponent d k * k := by unfold exponent; positivity
  have hgain := gain_rectangle x n hw hx hD ht hη hidx (by simpa only [hn] using hb)
  simpa only [hn, Q] using hgain

end Q484.MovingCompare



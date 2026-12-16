import Q484.MovingCompare.LetterInput
import Q484.MovingCompare.Comparison
import Q484.Tensor.CoordinateGain

namespace Q484.MovingCompare
open Q484.Tensor Q484.Stopping Real
open scoped Classical

theorem rectangleVolume {d k N : ℕ} {S : AddSubgroup ((Fin k → Fin d) → ZMod N)}
    {D η : ℝ} {W : Submodule ℚ ((Fin k → Fin d) → ℚ)}
    (hD : 1 ≤ D) (hη : 0 ≤ η) (h : satisfies S D η W) :
    let idx := ((S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index : ℝ)
    ∃ w : ℕ, 0 < w ∧ ∃ v : Module.Basis (Fin w) ℤ (lattice W),
      D ^ (η + 2 * exponent d k * k * w) * (∏ i, ‖(v i).val‖) ≤ idx ∧
      let Q := ((∏ i, sideMultiplier (fun j => ‖(v j).val‖)
        D (2 * exponent d k * k) η i : ℕ) : ℝ)
      ∀ n A H s u b ρ rows : ℕ,
        let I := rows ^ n
        idx ≤ (rows : ℝ) * Q → 0 < u → 0 < b → 0 < A → 0 < I → 0 < H →
        (A : ℝ)*I*H ≤ 2^s*b*(1+1/(u : ℝ)^200) →
        log b + log H + 1 + 7*log 2 + 600*log u ≤ (n : ℝ)*(η/2 * log D - w) →
        (ρ : ℝ) ≤ (A : ℝ)*I*H*((u : ℝ)^500)⁻¹ →
        LetterVolume s b u A I H ρ := by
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
  intro Q n A H s u b ρ rows I hrows hu hb ha hi hh vol haux rank
  have ht : 0 ≤ 2 * exponent d k * k := by unfold exponent; positivity
  have hv := gain_rectangle x n hw hx hD ht hη hidx (by simpa only [hn] using hbudget)
  simp only [hn] at hv
  refine ⟨ha,hi,hh,vol,uniform_gain A I H s u b hu hb ha hi hh vol ?_,rank⟩
  unfold I
  rw [Nat.cast_pow]
  have hQ : 0 < Q := hv.2.1
  have hl : ⌈idx / Q⌉₊ ≤ rows := Nat.ceil_le.mpr ((div_le_iff₀ hQ).mpr hrows)
  have hp : (0 : ℝ) < ⌈idx / Q⌉₊ := (div_pos hidx hQ).trans_le (Nat.le_ceil _)
  exact (haux.trans hv.1).trans (Real.log_le_log (pow_pos hp n)
    (pow_le_pow_left₀ hp.le (Nat.cast_le.mpr hl) n))

end Q484.MovingCompare

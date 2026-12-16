import Q484.NodeVary.StoppingComplex
import Q484.General.DenseSelection
import Q484.Tensor.Tests
import Q484.Scales.Height

namespace Q484.NodeVary
open Filter Q484.Main Q484.Stopping Q484.Scales
open scoped Classical

private theorem basis_budget {κ : Type} [Fintype κ] {d k w : ℕ}
    (hd : 0 < d) (hk : 0 < k) (hw : w ≤ d) (x : Fin w → κ → ℤ)
    (hx : ∀ i, x i ≠ 0) {B D t : ℝ} (hB : 0 < B) (hmax : ∀ i, ‖x i‖ ≤ B)
    (hD : 1 ≤ D) (ht : D ≤ t)
    (hlog : Real.log B ≤ 1 / (4 * (d : ℝ)) * Real.log D) :
    D ^ ((1 : ℝ) / 2 + 2 * (1 / (100 * (d : ℝ) * k)) * k * w) *
      (∏ i, ‖x i‖) ≤ t := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hD' := zero_lt_one.trans_le hD
  have hlogD := Real.log_nonneg hD
  have hnr (i : Fin w) : 0 < ‖x i‖ := norm_pos_iff.mpr (hx i)
  have hp : 0 < ∏ i, ‖x i‖ := Finset.prod_pos fun i _ => hnr i
  have hsum : (∑ i, Real.log ‖x i‖) ≤ (1 : ℝ) / 4 * Real.log D := by
    calc
      _ ≤ ∑ _i : Fin w, 1 / (4 * (d : ℝ)) * Real.log D :=
        Finset.sum_le_sum fun i _ =>
          ((Real.log_le_log_iff (hnr i) hB).mpr (hmax i)).trans hlog
      _ = (w : ℝ) * (1 / (4 * (d : ℝ)) * Real.log D) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (1 / (4 * (d : ℝ)) * Real.log D) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by positivity)
      _ = _ := by field_simp
  apply le_trans _ ht
  apply (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hD' _) hp) hD').mp
  rw [Real.log_mul (Real.rpow_pos_of_pos hD' _).ne' hp.ne', Real.log_rpow hD',
    Real.log_prod (fun i _ => (hnr i).ne')]
  have h := mul_le_mul_of_nonneg_right (Tensor.test_exponent_le hd hk hw) hlogD
  linarith only [hsum, h, hlogD]

/-- The selected lattice meets the comparison height test uniformly in the subgroup. -/
theorem stoppingSatisfies {d₀ k p b d : ℕ}
    {e : Fin k → Fin d₀} {x : (Fin k → Fin d₀) → ℂ}
    {G : Set ((Fin k → Fin d₀) → ℤ)} {j q : ℕ → ℕ} {P : ℕ → Finset ℕ}
    (hd : d = d₀ ^ k) (hk : 0 < k) (hb : 0 < b)
    (sel : ∀ᶠ r in atTop, General.DenseSelectedAt e x G k p b d r (j r) (q r) (P r)) :
    let F := fun r => General.stageSystem x G d (level b d) (cutoff b) r (j r)
    let m := fun r => sampledIndex (F r) (P r) (q r)
    ∀ᶠ r in atTop, ∀ S : AddSubgroup ((Fin k → Fin d₀) → ZMod (m r ^ k)),
      degree b r (j r) ≤ (S ⊔ (integralSolutions (F r)).toAddSubgroup.map
        (reduceIntegral (m r ^ k))).index →
      MovingCompare.satisfies S (degree b r (j r) : ℝ) (1/2) (equationSpace ℚ (F r)) := by
  intro F m
  have hj := sel.mono fun _ h => h.stage
  obtain ⟨r₀,hr₀⟩ := hj.exists
  have hdpos : 0 < d := Nat.zero_lt_of_lt hr₀
  filter_upwards [sel, (degree_top_stages hb hj).eventually (eventually_ge_atTop 1),
    (height_littleO hb hj).bound (by positivity : 0 < 1 / (4 * (d : ℝ)))] with r hs hD hlog
  intro S hS
  unfold MovingCompare.satisfies MovingCompare.exponent
  rw [lattice_equationSpace, ← hd]
  obtain ⟨hw,hw',w,B,hB,_⟩ := hs.basis
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin] at hw hw'
  refine ⟨w, hw, B, ?_⟩
  have hD' : (1:ℝ) ≤ (degree b r (j r) : ℝ) := by exact_mod_cast hD
  refine basis_budget hdpos hk hw' (fun i => (B i).val) ?_
    (B := (2:ℝ)^Scales.count b r (j r)) (by positivity) ?_ hD' (by exact_mod_cast hS) ?_
  · intro i hi
    exact B.ne_zero i (Subtype.ext hi)
  · intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro y
    rw [Int.norm_eq_abs]
    exact_mod_cast hB i y
  · change ‖Real.log ((2:ℝ)^Scales.count b r (j r))‖ ≤
      1/(4*(d:ℝ))*‖Real.log (degree b r (j r):ℝ)‖ at hlog
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hD')] at hlog
    exact (le_abs_self _).trans hlog

#print axioms stoppingSatisfies
end Q484.NodeVary

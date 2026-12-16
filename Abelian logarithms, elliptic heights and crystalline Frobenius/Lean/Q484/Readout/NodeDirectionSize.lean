import Q484.Readout.JetBridge
import Q484.Readout.NodeEval
import Q484.Criterion.SelectedJets

namespace Q484.Readout
open Filter MvPolynomial Q484.Main Q484.Criterion

theorem nodeDirectionSize {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (f : MvPolynomial ι ℚ) (a : ι → ℤ) (D : ℕ) :
    ∃ e : ℕ, ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, L ≤ m^D → ∀ x : Option (ι → Fin L),
      ‖polyH k (pureCoordinates k) (jetMatrix (Q484.Criterion.gridPoint a x))
        (jetMatrix (fun i => (a i : ℂ))) (jetDirection ι ℂ)
        (aeval (Q484.Criterion.gridPoint a x) f) (aeval (fun i => (a i : ℂ)) f)‖ ≤
        (m : ℝ)^e := by
  choose d hd using fun w : Fin k → Letter ι =>
    nodeEval_polynomial_bound (jetTensor k (fun i => (a i : ℚ)) (jetDirection ι ℚ) f w) (D+1)
  obtain ⟨b,hb⟩ := exists_nat_gt ‖fun i => (a i : ℂ)‖
  refine ⟨Finset.univ.sup d, ?_⟩
  filter_upwards [eventually_all.mpr hd, eventually_ge_atTop b, eventually_ge_atTop 1]
    with m hm hmb hm1
  intro L hL x
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hz : ‖Q484.Criterion.gridPoint a x‖ ≤ (m : ℝ)^(D+1) := by
    cases x with
    | none =>
      exact hb.le.trans ((Nat.cast_le.mpr hmb).trans
        (by simpa using pow_le_pow_right₀ h (show 1 ≤ D+1 by omega)))
    | some x =>
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      change ‖((x i).val : ℂ)‖ ≤ _
      rw [Complex.norm_natCast]
      exact le_trans (by exact_mod_cast ((x i).isLt.le.trans hL) :
        ((x i).val : ℝ) ≤ (m : ℝ)^D) (pow_le_pow_right₀ h (Nat.le_succ D))
  rw [← jetTensor_evaluate]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro w
  exact (hm w _ hz).trans (pow_le_pow_right₀ h (Finset.le_sup (f := d) (Finset.mem_univ w)))

end Q484.Readout

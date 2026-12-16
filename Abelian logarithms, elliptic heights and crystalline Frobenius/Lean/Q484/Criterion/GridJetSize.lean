import Q484.Criterion.SelectedJets
import Q484.Readout.NodeGrowth

namespace Q484.Criterion
open Filter MvPolynomial Q484.Main Q484.Readout
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A common polynomial bound for the anchor and every Cartesian grid of
polynomially bounded side length. -/
theorem gridJetSize (k : ℕ) {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix ι ι ℂ)
    (f : MvPolynomial ι ℚ) (a : ι → ℤ) (D : ℕ) :
    ∃ d : ℕ, ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, L ≤ m^D → ∀ i : Option (ι → Fin L),
      ‖gridJet k τ U f a i‖ ≤ (m : ℝ)^d := by
  let b := fun j => (a j : ℂ)
  obtain ⟨r,hr⟩ := node_growth k τ U b f b (D+1)
  refine ⟨r+1, ?_⟩
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hr, eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop ‖b‖),
    ht.eventually (eventually_ge_atTop (2 * ‖sample k τ U b‖))] with m hg hm hb hs
  intro L hL i
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hz : ‖gridPoint a i‖ ≤ (m : ℝ)^(D+1) := by
    cases i with
    | none =>
      refine hb.trans ?_
      simpa using pow_le_pow_right₀ h1 (show 1 ≤ D+1 by omega)
    | some x =>
      refine le_trans ?_ (pow_le_pow_right₀ h1 (Nat.le_succ D))
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (m : ℝ)^D)).mpr
      intro j
      change ‖((x j).val : ℂ)‖ ≤ _
      rw [Complex.norm_natCast]
      exact_mod_cast (x j).isLt.le.trans hL
  obtain ⟨htr,hev⟩ := hg _ hz
  have hsample : ‖sample k τ U (gridPoint a i)‖ ≤ (m : ℝ)^r * ‖sample k τ U b‖ := by
    rw [sample_eq_translate k hτ U b (gridPoint a i)]
    exact ((translate k τ U b (gridPoint a i)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right htr (norm_nonneg _))
  simp only [gridJet, jet_sample_transport]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, pow_succ]
  refine (add_le_add hsample (mul_le_mul_of_nonneg_right hev (norm_nonneg _))).trans ?_
  rw [← mul_add, ← two_mul]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

end Q484.Criterion

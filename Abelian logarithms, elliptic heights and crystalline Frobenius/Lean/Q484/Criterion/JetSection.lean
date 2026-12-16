import Q484.Criterion.SelectedJets

namespace Q484.Criterion
open Filter MvPolynomial Q484.Main Q484.Readout Q484.Stopping Q484.Scales Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One threshold supplies the actual section approximations on every
positive Cartesian subgrid, with no trace datum required. -/
theorem eventually_jet_section {k : ℕ} {τ : ℂ} (hτ : τ ≠ 0)
    (U : Matrix ι ι ℂ) (b : ι → ℂ) (f : MvPolynomial ι ℚ) (a : ι → ℤ)
    (Φ : PowerSpace ι k →L[ℂ] ℂ) (c : ℂ) (hc : c ≠ 0)
    (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (read : ∀ x, Φ (sample k τ U x) = c * aeval x f) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2*n →
    ∀ W : Submodule ℂ (PowerSpace ι k),
    (∀ u : ι → ℂ, ∀ x ∈ W, tensorShear k u x ∈ W) →
    Metric.infDist (sample k τ U b) (W : Set _) ≤ ((2:ℝ)^(n^5))⁻¹ →
    W ⊓ LinearMap.ker Φ.toLinearMap < W ∧
    ∀ L : ℕ, L ≤ m^D → ∀ i : Option (ι → Fin L),
      ∃ y ∈ W ⊓ LinearMap.ker Φ.toLinearMap,
        ‖gridJet k τ U f a i - y‖ ≤ ((2:ℝ)^(m^4))⁻¹ := by
  let z : ι → ℂ := fun i => (a i : ℂ)
  have hne : Φ (sample k τ U z) ≠ 0 := by rw [read]; exact mul_ne_zero hc ha
  obtain ⟨r, hr⟩ := node_growth k τ U b f z (D+1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.and (eventually_anchor_bounds Φ _ hne))
  let e := r + D + 1
  have hz := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ‖z‖)
  filter_upwards [eventually_ge_atTop 32, eventually_ge_atTop e,
    eventually_ge_atTop N, hz] with n hn he hNn hzn
  intro m hnm hm W stable close
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  obtain ⟨growth, bound⟩ := hN m (hNn.trans hnm)
  obtain ⟨hΦ, hZ, hmain⟩ := bound e (by unfold e; omega)
  obtain ⟨v, hv, hsmall, hprec⟩ := near_space W _ hn hnm hm he close
  have hge : (m : ℝ)^r ≤ (m:ℝ)^e := pow_le_pow_right₀ h1 (by unfold e; omega)
  have hM : 1 ≤ (m:ℝ)^e := one_le_pow₀ h1
  have ht := (growth z (by
    refine hzn.trans ((show (n:ℝ) ≤ m by exact_mod_cast hnm).trans ?_)
    simpa using (pow_le_pow_right₀ h1 (show 1 ≤ D+1 by omega)))).1.trans hge
  have anchor := anchor_loss hM (norm_nonneg _) hmain (norm_nonneg _) hΦ ht hsmall
  have near (L : ℕ) (hl : L ≤ m^D) : W ⊓ LinearMap.ker Φ.toLinearMap < W ∧
      ∀ i : Option (ι → Fin L), ∃ y ∈ W ⊓ LinearMap.ker Φ.toLinearMap,
        ‖gridJet k τ U f a i - y‖ ≤ ((2:ℝ)^(m^4))⁻¹ := by
    let x : Option (ι → Fin L) → ι → ℂ := gridPoint a
    have hnz (i : Option (ι → Fin L)) : ‖x i‖ ≤ (m:ℝ)^(D+1) := by
      cases i with
      | none =>
        refine hzn.trans ((show (n:ℝ) ≤ m by exact_mod_cast hnm).trans ?_)
        simpa using (pow_le_pow_right₀ h1 (show 1 ≤ D+1 by omega))
      | some i =>
        refine le_trans ?_ (pow_le_pow_right₀ h1 (Nat.le_succ D))
        apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (m:ℝ)^D)).mpr
        intro l
        change ‖((i l).val : ℂ)‖ ≤ _
        rw [Complex.norm_natCast]
        exact_mod_cast (i l).isLt.le.trans hl
    by_contra bad
    refine stableCriterion (0 : ℂ) W Φ (fun i => translate k τ U b (x i))
      (fun _ => stable _) (sample k τ U b) v hv (fun _ => 1)
      (fun i => aeval (x i) f) (fun i => sample k τ U (x i))
      (fun i => sample_eq_translate k hτ U b (x i)) none c ((2:ℝ)^(m^4))⁻¹
      ha (fun i => read (x i)) anchor ?_ ?_ rfl
    · intro i
      have hm' : 0 < (m:ℝ)^e := zero_lt_one.trans_le hM
      have hpos : 0 < ‖Φ (sample k τ U z)‖ / 2 :=
        pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hmain) hm'.le
      have hem : ‖sample k τ U b - v‖ ≤ 1 :=
        (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hM (n := 3))).trans hsmall.le
      exact (precision_loss hM (norm_nonneg _) hem hpos hmain (norm_nonneg _) (norm_nonneg _)
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        ((growth _ (hnz i)).1.trans hge) ht hZ hΦ ((growth _ (hnz i)).2.trans hge)
        (by simpa using hM : ‖(1 : ℂ)‖ ≤ (m:ℝ)^e)).trans hprec
    · intro _ strict hs
      apply bad
      refine ⟨strict, ?_⟩
      intro i
      obtain ⟨y,hy,hy'⟩ := hs i
      refine ⟨y,hy,?_⟩
      rw [transformedSample, one_smul] at hy'
      unfold gridJet
      rw [jet_sample_transport]
      exact hy'
  exact ⟨(near 0 (Nat.zero_le _)).1, fun L hL => (near L hL).2⟩

end Q484.Criterion

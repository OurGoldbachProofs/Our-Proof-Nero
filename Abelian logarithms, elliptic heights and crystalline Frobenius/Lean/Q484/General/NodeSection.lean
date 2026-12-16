import Q484.General.Dimension
import Q484.General.Orbit
import Q484.Main.Near


namespace Q484.General

open Filter MvPolynomial Q484.Criterion Module

variable {κ θ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype θ] [DecidableEq θ]
    [Fintype ι] [DecidableEq ι]

private theorem section_eventual_scalar_le_nat (x : ℝ) :
    ∀ᶠ m : ℕ in atTop, x ≤ (m : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hn.le.trans (Nat.cast_le.mpr hm)

private theorem sectionNodeEval_polynomial_bound (f : MvPolynomial ι ℂ) (D : ℕ) :
    ∃ d : ℕ, ∀ᶠ m : ℕ in atTop, ∀ z : ι → ℂ, ‖z‖ ≤ (m : ℝ)^D →
      ‖aeval z f‖ ≤ (m : ℝ)^d := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨1, ?_⟩
    filter_upwards [section_eventual_scalar_le_nat ‖algebraMap ℂ ℂ c‖] with m hm
    intro z _
    rw [aeval_C, pow_one]
    exact hm
  | add f g hf hg =>
    obtain ⟨i, hi⟩ := hf
    obtain ⟨j, hj⟩ := hg
    refine ⟨max i j + 1, ?_⟩
    filter_upwards [hi, hj, section_eventual_scalar_le_nat 2] with m h₁ h₂ hm
    intro z hz
    have h : (1 : ℝ) ≤ m := by linarith
    rw [map_add, pow_succ]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ (m : ℝ)^(max i j) + (m : ℝ)^(max i j) :=
        add_le_add ((h₁ z hz).trans (pow_le_pow_right₀ h (le_max_left i j)))
          ((h₂ z hz).trans (pow_le_pow_right₀ h (le_max_right i j)))
      _ ≤ _ := by
        rw [← mul_two]
        exact mul_le_mul_of_nonneg_left hm (by positivity)
  | mul_X f i hf =>
    obtain ⟨d, hd⟩ := hf
    refine ⟨d + D, ?_⟩
    filter_upwards [hd] with m hm
    intro z hz
    rw [map_mul, aeval_X, norm_mul, pow_add]
    exact mul_le_mul (hm z hz) ((norm_le_pi_norm z i).trans hz)
      (norm_nonneg _) (by positivity)

private theorem sectionNodeEval_bound (f : MvPolynomial ι ℂ) (a : ι → ℂ) (D : ℕ) :
    ∃ d : ℕ, ∀ᶠ m : ℕ in atTop, ∀ z : ι → ℂ, ‖z‖ ≤ (m : ℝ)^D →
      ‖aeval z f / aeval a f‖ ≤ (m : ℝ)^d := by
  obtain ⟨d, hd⟩ := sectionNodeEval_polynomial_bound f D
  refine ⟨d + 1, ?_⟩
  filter_upwards [hd, section_eventual_scalar_le_nat ‖(aeval a f)⁻¹‖] with m hm ha
  intro z hz
  rw [div_eq_mul_inv, norm_mul, pow_succ]
  exact mul_le_mul (hm z hz) ha (norm_nonneg _) (by positivity)

/-- One threshold for the entire ball of nodes and multipliers. -/
theorem node_section (T : Matrix κ κ (MvPolynomial θ ℤ)) (h : κ → ℂ)
    (Z : (ι → ℂ) → κ → ℂ) (C : ℝ) (D : ℕ)
    (orbit : ∀ z, ∃ u : θ → ℂ,
      Z z = (T.map (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) u)).mulVec h ∧
        ‖u‖ ≤ C*(1+‖z‖)^D)
    (f : MvPolynomial ι ℂ) (a : ι → ℂ) (Φ : (κ → ℂ) →L[ℂ] ℂ)
    (c : ℂ) (ha : aeval a f ≠ 0) (hc : c ≠ 0)
    (read : ∀ z, Φ (Z z) = c * aeval z f)
    (B : ℕ) (n m : ℕ → ℕ) (W : ℕ → Submodule ℂ (κ → ℂ))
    (hN : Tendsto n atTop atTop)
    (sizes : ∀ᶠ r in atTop, n r ≤ m r ∧ m r ≤ 2*n r)
    (stable : ∀ᶠ r in atTop, ∀ x ∈ W r, ∀ u : θ → ℂ,
      (T.map (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) u)).mulVec x ∈ W r)
    (close : ∀ᶠ r in atTop, Metric.infDist h (W r : Set _) ≤ ((2:ℝ)^((n r)^5))⁻¹) :
    ∀ᶠ r in atTop, W r ⊓ LinearMap.ker Φ.toLinearMap < W r ∧
      ∀ (z : ι → ℂ) (d : ℂ), ‖z‖ ≤ (m r:ℝ)^B → ‖d‖ ≤ (m r:ℝ)^B →
        ∃ y ∈ W r ⊓ LinearMap.ker Φ.toLinearMap,
          ‖d • (Z z - (aeval z f / aeval a f) • Z a) - y‖ ≤ ((2:ℝ)^((m r)^4))⁻¹ := by
  obtain ⟨j, hj⟩ := orbit_growth T h Z C D orbit (B+1)
  obtain ⟨k, hk⟩ := sectionNodeEval_bound f a (B+1)
  have hne : Φ (Z a) ≠ 0 := by rw [read]; exact mul_ne_zero hc ha
  have hz := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ‖a‖)
  obtain ⟨N, hbound⟩ := eventually_atTop.1
    (hj.and (hk.and (hz.and (Main.eventually_anchor_bounds Φ _ hne))))
  let e := j + k + B + 1
  have hlarge := hN.eventually (eventually_ge_atTop (N + e + 32))
  filter_upwards [sizes, stable, close, hlarge] with r pair inv near large
  obtain ⟨hl, hu⟩ := pair
  have preserve (u : θ → ℂ) : ∀ y ∈ W r, orbitMap T u y ∈ W r :=
    fun y hy => inv y hy u
  obtain ⟨growth, ratio, za, bound⟩ := hbound (m r) (by omega)
  obtain ⟨hΦ, hZ, hmain⟩ := bound e (by unfold e; omega)
  obtain ⟨v, hv, small, prec⟩ := Main.near_space (W r) h (d := e)
    (by omega) hl hu (by omega) near
  have h1 : (1:ℝ) ≤ m r := by exact_mod_cast (show 1 ≤ m r by omega)
  let M := (m r:ℝ)^e
  have hM : 1 ≤ M := one_le_pow₀ h1
  have he : ‖h - v‖ ≤ 1 :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hM (n := 3))).trans small.le
  have approx (z : ι → ℂ) (hz' : ‖z‖ ≤ (m r:ℝ)^(B+1)) :
      ∃ x ∈ W r, ‖Z z - x‖ ≤ M * ‖h - v‖ := by
    obtain ⟨u, eq, le⟩ := growth z hz'
    refine ⟨orbitMap T u v, preserve u _ hv, ?_⟩
    rw [eq, ← map_sub]
    exact ((orbitMap T u).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (le.trans (pow_le_pow_right₀ h1 (by unfold e; omega))) (norm_nonneg _))
  obtain ⟨x, hx, err⟩ := approx a (za.trans (by
    simpa using (pow_le_pow_right₀ h1 (show 1 ≤ B+1 by omega))))
  have anchor := Main.anchor_loss hM (norm_nonneg _) hmain (zero_le_one.trans hM) hΦ
    (le_refl M) small
  obtain ⟨hn, hlower, hupper⟩ := anchorBounds Φ
    ((mul_le_mul_of_nonneg_left err (norm_nonneg Φ)).trans_lt anchor)
  refine ⟨lt_of_le_not_ge inf_le_left (fun hle => hn (hle hx).2), ?_⟩
  intro z d hnode hd
  have hz' := hnode.trans (pow_le_pow_right₀ h1 (Nat.le_succ _))
  obtain ⟨y, hy, ey⟩ := approx z hz'
  let q := aeval z f / aeval a f
  have hq : ‖q‖ ≤ M := (ratio z hz').trans (pow_le_pow_right₀ h1 (by unfold e; omega))
  have hd' : ‖d‖ ≤ M := hd.trans (pow_le_pow_right₀ h1 (by unfold e; omega))
  have hzero : Φ (d • (Z z - q • Z a)) = 0 := by
    simp only [map_smul, map_sub, read, smul_eq_mul, q]
    field_simp
    <;> ring
  have hmem : d • (y - q • x) ∈ W r := (W r).smul_mem _ ((W r).sub_mem hy ((W r).smul_mem _ hx))
  obtain ⟨w, hw, hw0, ew⟩ := kernelApprox (W r) Φ hzero hmem hx hn
  have hp := half_pos (norm_pos_iff.mpr hne)
  have h0 := zero_le_one.trans hM
  have budget := (Main.precision_loss hM (norm_nonneg _) he hp hmain h0 h0
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    le_rfl le_rfl hZ hΦ hq hd').trans prec
  refine ⟨w, ⟨hw, hw0⟩, ew.trans (le_trans ?_ budget)⟩
  have hdiv := div_le_div_of_nonneg_left (norm_nonneg Φ) hp hlower
  have hnorm := hupper.trans (add_le_add le_rfl err)
  refine mul_le_mul (add_le_add le_rfl
    (mul_le_mul hdiv hnorm (norm_nonneg _) (by positivity))) ?_ (norm_nonneg _) (by positivity)
  rw [← smul_sub, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [show Z z - q • Z a - (y - q • x) = Z z - y - q • (Z a - x) by rw [smul_sub]; abel]
  refine (norm_sub_le _ _).trans (add_le_add ey ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left err (norm_nonneg _)

theorem node_section_dist (T : Matrix κ κ (MvPolynomial θ ℤ)) (h : κ → ℂ)
    (Z : (ι → ℂ) → κ → ℂ) (C : ℝ) (D : ℕ)
    (orbit : ∀ z, ∃ u : θ → ℂ,
      Z z = (T.map (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) u)).mulVec h ∧
        ‖u‖ ≤ C*(1+‖z‖)^D)
    (f : MvPolynomial ι ℂ) (a : ι → ℂ) (Φ : (κ → ℂ) →L[ℂ] ℂ)
    (c : ℂ) (ha : aeval a f ≠ 0) (hc : c ≠ 0)
    (read : ∀ z, Φ (Z z) = c * aeval z f)
    (B : ℕ) (n m : ℕ → ℕ) (W : ℕ → Submodule ℂ (κ → ℂ))
    (hN : Tendsto n atTop atTop)
    (sizes : ∀ᶠ r in atTop, n r ≤ m r ∧ m r ≤ 2*n r)
    (stable : ∀ᶠ r in atTop, ∀ x ∈ W r, ∀ u : θ → ℂ,
      (T.map (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) u)).mulVec x ∈ W r)
    (close : ∀ᶠ r in atTop, Metric.infDist h (W r : Set _) ≤ ((2:ℝ)^((n r)^5))⁻¹) :
    ∀ᶠ r in atTop, W r ⊓ LinearMap.ker Φ.toLinearMap < W r ∧
      ∀ (z : ι → ℂ) (d : ℂ), ‖z‖ ≤ (m r:ℝ)^B → ‖d‖ ≤ (m r:ℝ)^B →
        Metric.infDist (d • (Z z - (aeval z f / aeval a f) • Z a))
          ((W r ⊓ LinearMap.ker Φ.toLinearMap : Submodule ℂ (κ → ℂ)) : Set _) ≤
            ((2:ℝ)^((m r)^4))⁻¹ := by
  filter_upwards [node_section T h Z C D orbit f a Φ c ha hc read B n m W hN sizes stable close]
    with r hr
  refine ⟨hr.1, ?_⟩
  intro z d hz hd
  obtain ⟨y, hy, err⟩ := hr.2 z d hz hd
  rw [← dist_eq_norm] at err
  exact (Metric.infDist_le_dist_of_mem hy).trans err

end Q484.General

import Q484.General.Dimension
import Q484.General.Orbit
import Q484.Main.Near


namespace Q484.General

open Filter MvPolynomial Q484.Criterion Module

variable {κ θ ι K : Type} [Fintype κ] [DecidableEq κ] [Fintype θ] [DecidableEq θ]
    [Fintype ι] [DecidableEq ι] [Field K]

private theorem grid_eventual_scalar_le_nat (x : ℝ) :
    ∀ᶠ m : ℕ in atTop, x ≤ (m : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hn.le.trans (Nat.cast_le.mpr hm)

private theorem complexNodeEval_polynomial_bound (f : MvPolynomial ι ℂ) (D : ℕ) :
    ∃ d : ℕ, ∀ᶠ m : ℕ in atTop, ∀ z : ι → ℂ, ‖z‖ ≤ (m : ℝ)^D →
      ‖aeval z f‖ ≤ (m : ℝ)^d := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨1, ?_⟩
    filter_upwards [grid_eventual_scalar_le_nat ‖algebraMap ℂ ℂ c‖] with m hm
    intro z _
    rw [aeval_C, pow_one]
    exact hm
  | add f g hf hg =>
    obtain ⟨i, hi⟩ := hf
    obtain ⟨j, hj⟩ := hg
    refine ⟨max i j + 1, ?_⟩
    filter_upwards [hi, hj, grid_eventual_scalar_le_nat 2] with m h₁ h₂ hm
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

private theorem complexNodeEval_bound (f : MvPolynomial ι ℂ) (a : ι → ℂ) (D : ℕ) :
    ∃ d : ℕ, ∀ᶠ m : ℕ in atTop, ∀ z : ι → ℂ, ‖z‖ ≤ (m : ℝ)^D →
      ‖aeval z f / aeval a f‖ ≤ (m : ℝ)^d := by
  obtain ⟨d, hd⟩ := complexNodeEval_polynomial_bound f D
  refine ⟨d + 1, ?_⟩
  filter_upwards [hd, grid_eventual_scalar_le_nat ‖(aeval a f)⁻¹‖] with m hm ha
  intro z hz
  rw [div_eq_mul_inv, norm_mul, pow_succ]
  exact mul_le_mul (hm z hz) ha (norm_nonneg _) (by positivity)

/-- The stopping sequence can vary independently of the parametrization.
The trace is required only at stages of rank at least two. -/
theorem selected_grid (T : Matrix κ κ (MvPolynomial θ ℤ)) (h : κ → ℂ)
    (Z : (ι → ℂ) → κ → ℂ) (C : ℝ) (D : ℕ)
    (orbit : ∀ z, ∃ u : θ → ℂ,
      Z z = (T.map (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) u)).mulVec h ∧
        ‖u‖ ≤ C*(1+‖z‖)^D)
    (f : MvPolynomial ι ℂ) (a : ι → ℂ) (fp : K) (Φ : (κ → ℂ) →L[ℂ] ℂ)
    (c : ℂ) (ha : aeval a f ≠ 0) (hc : c ≠ 0)
    (read : ∀ z, Φ (Z z) = c * aeval z f)
    (u₁ u₂ : ι → ℂ) (hi : LinearIndependent ℂ ![Z u₁, Z u₂])
    (B : ℕ) (n m : ℕ → ℕ) (W : ℕ → Submodule ℂ (κ → ℂ))
    (hN : Tendsto n atTop atTop)
    (sizes : ∀ᶠ r in atTop, n r ≤ m r ∧ m r ≤ 2*n r)
    (stable : ∀ᶠ r in atTop, ∀ x ∈ W r, ∀ u : θ → ℂ,
      (T.map (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) u)).mulVec x ∈ W r)
    (close : ∀ᶠ r in atTop, Metric.infDist h (W r : Set _) ≤ ((2:ℝ)^((n r)^5))⁻¹)
    (trace : ∀ᶠ r in atTop, 2 ≤ finrank ℂ (W r) →
      ∃ (count : ℕ) (nodes : Fin count → ι → ℂ) (d : Option (Fin count) → ℂ),
      (∀ i, ‖nodes i‖ ≤ (m r:ℝ)^B) ∧ (∀ i, ‖d i‖ ≤ (m r:ℝ)^B) ∧
      Nonempty (TraceData fp (W r) Φ d
        (fun i => aeval (Option.elim i a nodes) f)
        (fun i => Z (Option.elim i a nodes)) none ((2:ℝ)^((m r)^4))⁻¹)) :
    fp ≠ 0 := by
  obtain ⟨s, hs, _⟩ := orbit u₁
  obtain ⟨t, ht, _⟩ := orbit u₂
  have hind : LinearIndependent ℂ ![orbitMap T s h, orbitMap T t h] := by
    rw [hs, ht] at hi
    exact hi
  have hdim := hN.eventually (eventually_two_images (h := h) (orbitMap T s) (orbitMap T t) hind)
  obtain ⟨j, hj⟩ := orbit_growth T h Z C D orbit (B+1)
  obtain ⟨k, hk⟩ := complexNodeEval_bound f a (B+1)
  have hne : Φ (Z a) ≠ 0 := by rw [read]; exact mul_ne_zero hc ha
  have hz := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ‖a‖)
  obtain ⟨N, hbound⟩ := eventually_atTop.1
    (hj.and (hk.and (hz.and (Main.eventually_anchor_bounds Φ _ hne))))
  let e := j + k + B + 1
  have hlarge := hN.eventually (eventually_ge_atTop (N + e + 32))
  obtain ⟨r, ⟨hl, hu⟩, inv, near, tr, rank, large⟩ :=
    (sizes.and (stable.and (close.and (trace.and (hdim.and hlarge))))).exists
  have preserve (u : θ → ℂ) : ∀ y ∈ W r, orbitMap T u y ∈ W r :=
    fun y hy => inv y hy u
  obtain ⟨count, nodes, d, hn, hd, ⟨data⟩⟩ := tr (rank _ (preserve s) (preserve t) near)
  obtain ⟨growth, ratio, za, bound⟩ := hbound (m r) (by omega)
  obtain ⟨hΦ, hZ, hmain⟩ := bound e (by unfold e; omega)
  obtain ⟨v, hv, small, prec⟩ := Main.near_space (W r) h (d := e)
    (by omega) hl hu (by omega) near
  have h1 : (1:ℝ) ≤ m r := by exact_mod_cast (show 1 ≤ m r by omega)
  let z : Option (Fin count) → ι → ℂ := fun i => Option.elim i a nodes
  have hnodes (i) : ‖z i‖ ≤ (m r:ℝ)^(B+1) := by
    cases i with
    | none =>
      refine za.trans ?_
      simpa using (pow_le_pow_right₀ h1 (show 1 ≤ B+1 by omega))
    | some i => exact (hn i).trans (pow_le_pow_right₀ h1 (Nat.le_succ _))
  choose u heq hnorm using fun i => growth (z i) (hnodes i)
  let M := (m r:ℝ)^e
  have hM : 1 ≤ M := one_le_pow₀ h1
  have hT (i) : ‖orbitMap T (u i)‖ ≤ M :=
    (hnorm i).trans (pow_le_pow_right₀ h1 (by unfold e; omega))
  have hr (i) : ‖aeval (z i) f / aeval a f‖ ≤ M :=
    (ratio _ (hnodes i)).trans (pow_le_pow_right₀ h1 (by unfold e; omega))
  have hd' (i) : ‖d i‖ ≤ M :=
    (hd i).trans (pow_le_pow_right₀ h1 (by unfold e; omega))
  have he : ‖h - v‖ ≤ 1 :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hM (n := 3))).trans small.le
  refine stableCriterion fp (W r) Φ (fun i => orbitMap T (u i))
    (fun i => preserve (u i)) h v hv d (fun i => aeval (z i) f) (fun i => Z (z i))
    heq none c _ ha (fun i => read (z i)) ?_ ?_ data.exclude
  · exact Main.anchor_loss hM (norm_nonneg _) hmain (norm_nonneg _) hΦ (hT none) small
  · intro i
    exact (Main.precision_loss hM (norm_nonneg _) he (half_pos (norm_pos_iff.mpr hne))
      hmain (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) (hT i) (hT none) hZ hΦ (hr i) (hd' i)).trans prec

end Q484.General

import Q484.Upper.GridTargets
import Q484.General.DenseSelection

namespace Q484.JointCrystal
open Q484.Main (sampledIndex stageSize stageSize_ge)
open Q484.General Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open Q484.Upper
open scoped Classical
set_option maxHeartbeats 2700000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {e : ι} {v : ι → ℂ} {G : Set (ι → ℤ)}
    {k₀ p b d : ℕ} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ}

theorem curveBoxScales (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, DenseSelectedAt e v G k₀ p b d r (j r) (q r) (pool r)) :
    PaperScale (fun r => sampledIndex (stageSystem v G d (level b d) (cutoff b) r (j r))
      (pool r) (q r)) (fun r => degree b r (j r)) :=
  conditioned_scales (F := fun r => stageSystem v G d (level b d) (cutoff b) r (j r))
    (P := pool) (q := q) (k := k₀) (p := p) (e := e) (x := v)
    hb (hs.mono fun _ h => h.stage) (hs.mono fun _ h => h.sampling)

theorem curveBox_target (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, DenseSelectedAt e v G k₀ p b d r (j r) (q r) (pool r)) (a : ℝ) :
    ∀ᶠ r in atTop,
      let F := stageSystem v G d (level b d) (cutoff b) r (j r)
      let P := pool r
      let m := sampledIndex F P (q r)
      let D := degree b r (j r)
      ∀ {w : ℕ} (A : Matrix ι (Fin w) ℤ),
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) →
      ∃ u : Fin w → ℂ, ∀ g,
        ‖v g - ∑ i, (A g i : ℂ) * u i‖ * (2:ℝ)^(m^3) ≤
          (2:ℝ)^(-4 * precision a m D) / 2 := by
  filter_upwards [hs,target_scale (curveBoxScales hb hs) a] with r sel scale
  intro F P m D w A hQ
  let n := stageSize d (level b d r) (j r)
  obtain ⟨_,_,_,_,hm,_⟩ := sel.sampling
  have hp : 0 < ((2:ℝ)^(n^5))⁻¹ := by positivity
  have hnear := sel.close.trans_lt (show ((2:ℝ)^(n^5))⁻¹ < 2*((2:ℝ)^(n^5))⁻¹ by linarith)
  obtain ⟨x,hx,he⟩ := (Metric.infDist_lt_iff ⟨0,(equationSpace ℂ F).zero_mem⟩).mp hnear
  rw [dist_eq_norm] at he
  obtain ⟨u,hu⟩ := target_span A hQ x hx
  refine ⟨u, fun g => ?_⟩
  rw [← hu g]
  exact (mul_le_mul_of_nonneg_right
    ((norm_le_pi_norm (v - x) g).trans he.le)
    (by positivity : 0 ≤ (2:ℝ)^(m^3))).trans (scale n hm)

theorem curveBox_coefficients (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, DenseSelectedAt e v G k₀ p b d r (j r) (q r) (pool r)) (a : ℝ) :
    ∀ᶠ r in atTop,
      let F := stageSystem v G d (level b d) (cutoff b) r (j r)
      let P := pool r
      let m := sampledIndex F P (q r)
      let D := degree b r (j r)
      ∀ {w : ℕ} (A : Matrix ι (Fin w) ℤ)
        (B : Matrix (Fin w) ι ℤ),
      w ≤ d → B * A = 1 → (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b r (j r)) →
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) →
      ∃ u : Fin w → ℂ, (∀ i, ‖u i‖ ≤ (2:ℝ)^(m^2)) ∧
        ∀ g, ‖v g - ∑ i, (A g i : ℂ) * u i‖ ≤
          (2:ℝ)^(-4 * precision a m D) / 2 := by
  filter_upwards [hs,curveBox_target hb hs a,eventually_ge_atTop 1,
    target_coeff_scale (curveBoxScales hb hs) d (‖v‖ + 1)]
    with r sel near hr size
  intro F P m D w A B hw hBA hA hQ
  obtain ⟨u,hu⟩ := near A hQ
  have err : ∀ g, ‖v g - ∑ i, (A g i : ℂ) * u i‖ ≤
      (2:ℝ)^(-4 * precision a m D) / 2 := fun g =>
    (le_mul_of_one_le_right (norm_nonneg _) (show 1 ≤ (2:ℝ)^(m^3) from one_le_pow₀ (by norm_num))).trans (hu g)
  refine ⟨u,?_,err⟩
  obtain ⟨f,hf⟩ := target_minor A B hBA
  have hstep : step b (j r) ≤ cap b d :=
    (Nat.le_mul_of_pos_left _ (show 0 < 8*b by omega)).trans (cap_gt hb sel.stage.le).le
  have hl : Scales.count b r (j r) ≤ level b d r :=
    (Nat.pow_le_pow_right hr hstep).trans (Nat.lt_two_pow_self (n := r^cap b d)).le
  have hc : Scales.count b r (j r) ≤ m :=
    (hl.trans (stageSize_ge _ _ _ (one_le_pow₀ (by decide)))).trans sel.sampling.2.2.2.1
  have hp : 0 ≤ precision a m D := by unfold precision; positivity
  have he : (2:ℝ)^(-4 * precision a m D) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  intro t
  refine (target_cramer _ hf u (show 1 ≤ (2:ℝ)^m from one_le_pow₀ (by norm_num)) ?_ ?_ t).trans
    (size.2 w hw)
  · intro i l
    change ‖(A (f i) l : ℂ)‖ ≤ (2:ℝ)^m
    rw [Complex.norm_intCast]
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc)
    exact_mod_cast hA l (f i)
  · intro i
    have e := err (f i)
    rw [norm_sub_rev] at e
    exact (norm_le_norm_sub_add _ (v (f i))).trans
      ((add_le_add (e.trans (by linarith : (2:ℝ)^(-4 * precision a m D) / 2 ≤ 1))
        (norm_le_pi_norm (v) (f i))).trans ((add_comm _ _).le.trans size.1))

theorem curveBox_side (k : ℕ) (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, DenseSelectedAt e v G k₀ p b d r (j r) (q r) (pool r)) (a : ℝ) :
    ∀ᶠ r in atTop,
      let F := stageSystem v G d (level b d) (cutoff b) r (j r)
      let P := pool r
      let m := sampledIndex F P (q r)
      let D := degree b r (j r)
      ∀ {w : ℕ} (A : Matrix ι (Fin w) ℤ),
      (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b r (j r)) →
      (∀ g i, ‖(A g i : ℂ)‖ ≤ (2:ℝ)^(m^2)) ∧
      ∀ (enum : Fin d ≃ ι),
      let q₀ := sideMultiplier (fun j => ‖fun t => A (enum t) j‖) D (2*a*k) (1/2)
      (∀ i, q₀ i ≤ m) ∧
      ∀ {G : Type} [AddCommGroup G] [Finite G] (S T : AddSubgroup G),
        S.index = m → tileRows (S ⊔ T).index (∏ i, q₀ i) ≤ m := by
  have H := (curveBoxScales hb hs)
  filter_upwards [target_side H a k,eventually_ge_atTop 2,
    (H.D_m 1 (show (0:ℝ)<1 by norm_num)).def zero_lt_one] with r hside hr hD
  intro F P m D w A hA
  have hy : 2 ≤ window b r (j r) := by
    unfold window step
    exact hr.trans (Nat.le_self_pow (by positivity) _)
  have ha (g : ι) (i : Fin w) : |A g i| ≤ (D:ℤ) := by
    apply (hA i g).trans
    exact_mod_cast (Nat.pow_le_pow_left hy (Scales.count b r (j r)))
  have hdm : (D : ℝ) ≤ m := by
    change ‖(D:ℝ)^(1:ℝ)‖ ≤ 1 * ‖(m:ℝ)^(1:ℝ)‖ at hD
    simpa using hD
  constructor
  · intro g i
    rw [Complex.norm_intCast]
    have hle : |(A g i : ℝ)| ≤ (D:ℝ) := by exact_mod_cast ha g i
    apply (hle.trans hdm).trans
    have hle' : m ≤ 2^(m^2) := (Nat.le_self_pow (by decide : 2 ≠ 0) m).trans
      (Nat.lt_two_pow_self (n:=m^2)).le
    exact_mod_cast hle'
  · intro enum q₀
    refine ⟨hside _ ?_,?_⟩
    · intro i
      apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ D)).mpr
      intro x
      rw [Int.norm_eq_abs]
      exact_mod_cast ha (enum x) i
    · intro G _ _ S T hm
      exact target_tile_rows _ (target_sup_index_le S T hm)

end Q484.JointCrystal

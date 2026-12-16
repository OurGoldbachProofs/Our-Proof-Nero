import Q484.Quant.SampleCost
import Q484.Scales.UpperEnvelope
import Q484.Smooth.IdealNorm
import Q484.Smooth.PathBound

namespace Q484.Quant
open Q484.Scales Q484.Smooth Q484.Tensor Q484.Readout NumberField Module Filter

/-- The logarithm of a powered common path denominator is charged once,
independently of the number of entries or summands in the path. -/
theorem disc_path_cost {F I J α : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype J]
    {m k e : ℕ} {B : ℝ} (hm : 0 < m) (hB : B ≤ (m : ℝ))
    (h : (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m ^ k : ℕ) : ℝ) ^ e)
    (q t : ℕ) (ht : 0 < t)
    (L : List (Matrix I I F)) (E : Matrix I J F)
    (T : (Fin t → I) × (Fin t → J) → F)
    (hx : ∀ x, T x = pathTensor (L.prod * E) x.1 x.2)
    (den : α → Ideal (𝓞 F)) (s : Finset α) (hne : ∀ r ∈ s, den r ≠ ⊥)
    (hE : ∀ i j, ∃ r ∈ s, IdealClears (den r) (E i j))
    (hL : ∀ A ∈ L, ∀ i j, ∃ r ∈ s, IdealClears (den r) (A i j))
    {cost : ℝ}
    (hb : ((2 * (k * e + 1) : ℕ) : ℝ) * Real.logb 2 (m : ℝ) + q +
      t * (((L.length + 1 : ℕ) : ℝ) * (∑ r ∈ s, normalizedLogNorm (den r)) /
        Real.log 2) ≤ cost)
    (ht' : ∃ j, T j ≠ 0) : discCost (shiftFraction q T ht') ≤ cost := by
  let G := (∏ r ∈ s, den r) ^ (L.length + 1)
  have hG : G ≠ ⊥ := pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr hne)
  refine matrix_sample_disc_cost hm hB h q t ht (L.prod * E) T
    (fun x i => (x.1 i, x.2 i)) hx G hG
    (fun i j => pathEntry_clear den s E j L i _ le_rfl (fun a => hE a j) hL) ?_ ht'
  have heq : Real.logb 2 (Ideal.absNorm G : ℝ) / (finrank ℚ F : ℝ) =
      normalizedLogNorm G / Real.log 2 := by
    rw [Real.logb, div_right_comm]; rfl
  rw [heq, show normalizedLogNorm G = _ from normalizedLogNorm_prod_pow den s (L.length+1) hne]
  exact hb

theorem disc_budget {m D : ℕ → ℕ} (h : PaperScale m D)
    {l : ℕ} (hl : 0 < l) {a : ℝ} (ha : 0 < a) (k e : ℕ) (C : ℝ) :
    ∀ᶠ i in atTop, ∀ t n : ℕ, ∀ J : ℝ,
      (t : ℝ) ≤ (auxU l (m i) : ℝ)^100 → (n : ℝ) ≤ 5 * (auxU l (m i) : ℝ) →
      J ≤ (m i : ℝ) * smoothR (m i)^C * Real.log 2 →
      ((2 * (k * e + 1) : ℕ) : ℝ) * Real.logb 2 (m i : ℝ) +
        upperQ a (m i) (D i) + t * (n * J / Real.log 2) ≤ precision a (m i) (D i) := by
  let c : ℝ := ((2 * (k * e + 1) : ℕ) : ℝ)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [h.upper_envelope hl ha C, h.m_top.eventually (eventually_gt_atTop 0),
    h.D_top.eventually (eventually_gt_atTop 0),
    h.threshold (show 0 < a/2 by linarith) (c / Real.log 2)] with i hev hm hd hc
  intro t n J ht hn hj
  let U := (auxU l (m i) : ℝ)
  let W := (m i : ℝ) * smoothR (m i)^C
  have hw : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (smoothR_pos _).le _)
  obtain ⟨_, h12, _, _, hgrid, _⟩ := hev
  have hf : c * Real.logb 2 (m i : ℝ) + 0 ≤ (m i : ℝ) * (D i : ℝ)^(a/2) := by
    rw [add_zero, Real.logb]
    calc
      _ ≤ c * ((m i : ℝ) / Real.log 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          ((Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m i)).trans
            (sub_le_self _ zero_le_one)) h2.le) (by unfold c; positivity)
      _ = (m i : ℝ) * (c / Real.log 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  have hg : (t : ℝ) * (n * J / Real.log 2) ≤ (m i : ℝ) * (D i : ℝ)^(a/2) := by
    rw [mul_div_assoc]
    calc
      _ ≤ (t : ℝ) * (n * W) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ h2).mpr hj) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
      _ ≤ U^100 * (5 * U * W) :=
        mul_le_mul ht (mul_le_mul_of_nonneg_right hn hw)
          (mul_nonneg (Nat.cast_nonneg _) hw) (by positivity)
      _ = 5 * U^101 * W := by rw [show (101 : ℕ) = 100 + 1 by decide, pow_succ]; ring
      _ ≤ _ := hgrid
  have budget := upper_grid_budget hm hd h12 hf hg
  rw [add_zero, threshold_precision hd] at budget
  have hpow : (m i : ℝ) * (D i : ℝ)^a ≤ precision a (m i) (D i) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ D i from hd)) (by linarith : a ≤ 2*a)) (Nat.cast_nonneg _)
  refine le_trans ?_ hpow
  unfold c at budget
  linarith only [budget, Nat.cast_nonneg (α := ℝ) (upperQ a (m i) (D i)),
    show 0 ≤ (m i : ℝ) * (D i : ℝ)^a by positivity]

end Q484.Quant

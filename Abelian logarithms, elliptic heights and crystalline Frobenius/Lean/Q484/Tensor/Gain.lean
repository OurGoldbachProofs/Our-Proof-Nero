import Q484.Tensor.Rectangular

namespace Q484.Tensor
open Filter Asymptotics

-- Lines 710–735. Both estimates use the same lattice budget.
theorem gain_rectangle {w b : ℕ} (x : Fin w → Fin b → ℤ)
    (n : ℕ) {D t η d : ℝ} (hw : 0 < w) (hx : ∀ i, x i ≠ 0)
    (hD : 1 ≤ D) (ht : 0 ≤ t) (hη : 0 ≤ η) (hd : 0 < d)
    (budget : D ^ (η + t * (w : ℝ)) * (∏ i, ‖x i‖) ≤ d) :
    let Q := ((∏ i, sideMultiplier (fun j => ‖x j‖) D t η i : ℕ) : ℝ)
    (n : ℝ) * (η / 2 * Real.log D - w) ≤ Real.log ((⌈d / Q⌉₊ : ℝ)^n) ∧
    0 < Q ∧ Real.log (Q / d) ≤ -(η / 2 * Real.log D - w) := by
  intro Q
  have hq : 0 < Q := by
    unfold Q
    exact Nat.cast_pos.mpr (Finset.prod_pos fun i _ =>
      side_multiplier_pos (fun j => integral_side_norm_ge_one (x j) (hx j)) hD ht hη i)
  refine ⟨rectangular_repeat x n hw hx hD ht hη hd budget, hq, ?_⟩
  have h := Real.log_le_log hq (integral_side_product_le x hw hx hD ht hη budget)
  have hD' : 0 < D := zero_lt_one.trans_le hD
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hd.ne',
    Real.log_pow, Real.log_rpow hD'] at h
  rw [Real.log_div hq.ne' hd.ne']
  have htwo := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)) (Nat.cast_nonneg (α := ℝ) w)
  linarith

variable {ι : Type*} {l : Filter ι}

theorem gain_scale (U D : ι → ℝ) {η : ℝ} (hη : 0 < η) (w : ℕ)
    (hu : Tendsto (fun i => Real.log (U i)) l atTop)
    (hd : Tendsto (fun i => Real.log (D i) / Real.log (U i)) l atTop)
    (B : ℝ) :
    ∀ᶠ i in l, B * Real.log (U i) ≤ η / 2 * Real.log (D i) - w := by
  filter_upwards [tendsto_atTop.1 hu ((w : ℝ) + 1),
    tendsto_atTop.1 hd ((B + 1) / (η / 2))] with i hi hb
  have hpos : 0 < Real.log (U i) := lt_of_lt_of_le (by positivity) hi
  have h' := (le_div_iff₀ hpos).1 hb
  rw [div_mul_eq_mul_div] at h'
  have h := (div_le_iff₀ (half_pos hη)).1 h'
  linarith

-- n is polynomial in U. G is η log D / 2 minus w.
theorem gain_padding (n U G r : ι → ℝ) (p c : ℝ)
    (hu : Tendsto (fun i => Real.log (U i)) l atTop)
    (hg : ∀ B : ℝ, ∀ᶠ i in l, B * Real.log (U i) ≤ G i)
    (hp : ∀ᶠ i in l, 0 < U i ∧ 0 < n i ∧ 0 < r i ∧
      Real.log (n i) ≤ p * Real.log (U i) ∧ Real.log (r i) ≤ -G i) :
    (fun i => n i * r i) =o[l] (fun i => U i ^ (-c)) := by
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [hp, hg (p + c + 1), tendsto_atTop.1 hu (-Real.log ε)] with i hi hb he
  rcases hi with ⟨hu', hn, hr, hnp, hrg⟩
  simp only [Real.norm_eq_abs, abs_of_pos (mul_pos hn hr),
    abs_of_pos (Real.rpow_pos_of_pos hu' (-c))]
  apply (Real.log_le_log_iff (mul_pos hn hr)
    (mul_pos hε (Real.rpow_pos_of_pos hu' _))).1
  rw [Real.log_mul hn.ne' hr.ne', Real.log_mul hε.ne' (by positivity), Real.log_rpow hu']
  linarith

theorem gain_dimensions (n : ι → ℕ) (U G r A I H d s original error : ι → ℝ) (p : ℝ)
    (hu : Tendsto (fun i => Real.log (U i)) l atTop)
    (hg : ∀ B : ℝ, ∀ᶠ i in l, B * Real.log (U i) ≤ G i)
    (hp : ∀ᶠ i in l, 0 < U i ∧ 1 ≤ (n i : ℝ) ∧ 0 < r i ∧
      Real.log (n i) ≤ p * Real.log (U i) ∧ Real.log (r i) ≤ -G i)
    (he : ∀ c : ℝ, 0 < c → error =o[l] (fun i => U i ^ (-c)))
    (hsize : ∀ᶠ i in l, 0 < A i ∧ 0 < I i ∧ 0 < H i ∧ 0 < original i ∧
      Real.log (original i) ≤ s i + Real.log (d i) + error i ∧
      A i * I i * H i ≤ original i * (1 + r i)^n i)
    (hrep : ∀ᶠ i in l, (n i : ℝ) * G i ≤ Real.log (I i))
    (haux : ∀ᶠ i in l, Real.log (d i) + Real.log (H i) + error i ≤
      (n i : ℝ) * (G i / 2 - 1)) :
    (∀ c : ℝ, 0 < c → (fun i => error i + n i * r i) =o[l] (fun i => U i ^ (-c))) ∧
    (∀ᶠ i in l, Real.log (A i * I i * H i) ≤
      s i + Real.log (d i) + (error i + n i * r i)) ∧
    Tendsto (fun i => (s i - Real.log (A i) - 2 * Real.log (H i)) / Real.log (U i))
      l atTop := by
  have hstate : ∀ᶠ i in l, Real.log (A i * I i * H i) ≤
      s i + Real.log (d i) + (error i + n i * r i) := by
    filter_upwards [hp, hsize] with i hi hs
    rcases hs with ⟨ha, hi', hh, ho, hlog, hc⟩
    have hr := hi.2.2.1
    have h := Real.log_le_log (mul_pos (mul_pos ha hi') hh) hc
    rw [Real.log_mul ho.ne' (by positivity), Real.log_pow] at h
    have hh' := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + r i)) (Nat.cast_nonneg (α := ℝ) (n i))
    linarith
  refine ⟨fun c hc => (he c hc).add (gain_padding (fun i => n i) U G r p c hu hg ?_),
    hstate, cost_gain_limit A I H d s (fun i => error i + n i * r i) U ?_ hstate ?_ ?_⟩
  · filter_upwards [hp] with i hi
    exact ⟨hi.1, zero_lt_one.trans_le hi.2.1, hi.2.2⟩
  · filter_upwards [hsize, tendsto_atTop.1 hu 1] with i hi ht
    exact ⟨hi.1, hi.2.1, hi.2.2.1, zero_lt_one.trans_le ht⟩
  · filter_upwards [hp, hrep, haux, hg 0] with i hi hr ha h0
    have hle : r i ≤ 1 := (Real.log_le_log_iff hi.2.2.1 zero_lt_one).1 (by
      rw [Real.log_one]; linarith [hi.2.2.2.2])
    linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) (n i))]
  · refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hp, hrep, hg b, hg 0, tendsto_atTop.1 hu 1] with i hi hr hb h0 ht
    apply (le_div_iff₀ (zero_lt_one.trans_le ht)).2
    rw [zero_mul] at h0
    exact hb.trans ((le_mul_of_one_le_left h0 hi.2.1).trans hr)

end Q484.Tensor

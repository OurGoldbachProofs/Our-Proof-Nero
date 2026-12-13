import Mathlib
open Filter Topology
namespace GapsApp

theorem blockLength_tendsto :
    Tendsto (fun n : ℕ => ⌊Real.sqrt (Real.log n)⌋₊ + 4) atTop atTop := by
  have h : Tendsto (fun n : ℕ => ⌊Real.sqrt (Real.log n)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  exact tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) h

theorem blockEstimate (D a : ℕ → ℕ) (h : ∀ n, a n ≤ n ∧
    n < a n + ⌊Real.sqrt (Real.log (a n))⌋₊ + 4 ∧
    ⌊Real.log (a n)⌋₊ + 1 ≤ D n ∧
    D n ≤ ⌊Real.log (a n)⌋₊ + ⌊Real.sqrt (Real.log (a n))⌋₊ + 4) :
    Tendsto (fun n : ℕ => (D n : ℝ) / Real.log n) atTop (𝓝 1) := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lo : Tendsto (fun n : ℕ => 1 - Real.log 7 * (Real.log n)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (hl.inv_tendsto_atTop.const_mul (Real.log 7))
  have hi : Tendsto (fun n : ℕ => 1 + (Real.sqrt (Real.log n))⁻¹ +
      4 * (Real.log n)⁻¹) atTop (𝓝 1) := by
    simpa [Function.comp_def] using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (Real.tendsto_sqrt_atTop.comp hl).inv_tendsto_atTop).add
      (hl.inv_tendsto_atTop.const_mul 4)
  suffices hb : ∀ᶠ n : ℕ in atTop,
      1 - Real.log 7 * (Real.log n)⁻¹ ≤ (D n : ℝ) / Real.log n ∧
      (D n : ℝ) / Real.log n ≤ 1 + (Real.sqrt (Real.log n))⁻¹ + 4 * (Real.log n)⁻¹ from
    tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi (hb.mono fun _ => And.left)
      (hb.mono fun _ => And.right)
  filter_upwards [eventually_ge_atTop 5] with n hn
  obtain ⟨han,hna,hD,hD'⟩ := h n
  have apos : 1 ≤ a n := by
    by_contra! hh
    have ha : a n = 0 := by omega
    simp [ha] at hna
    omega
  have ha : (1 : ℝ) ≤ a n := by exact_mod_cast apos
  have hp : 0 < (a n : ℝ) := by linarith
  have hlog := Real.log_nonneg ha
  have hroot := Real.sq_sqrt hlog
  have hs : Real.sqrt (Real.log (a n)) ≤ a n := by
    nlinarith [Real.log_le_sub_one_of_pos hp, sq_nonneg (Real.sqrt (Real.log (a n)) - 1)]
  have hna' : (n : ℝ) < a n + (⌊Real.sqrt (Real.log (a n))⌋₊ : ℝ) + 4 := by
    exact_mod_cast hna
  have hn7 : (n : ℝ) ≤ 7 * a n := by
    linarith [Nat.floor_le (Real.sqrt_nonneg (Real.log (a n)))]
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have ln := Real.log_pos hn1
  have hlog7 := Real.log_le_log (by linarith : (0 : ℝ) < n) hn7
  rw [Real.log_mul (by norm_num) hp.ne'] at hlog7
  have hD1 : (⌊Real.log (a n)⌋₊ : ℝ) + 1 ≤ D n := by exact_mod_cast hD
  have hD2 : (D n : ℝ) ≤ (⌊Real.log (a n)⌋₊ : ℝ) +
      (⌊Real.sqrt (Real.log (a n))⌋₊ : ℝ) + 4 := by exact_mod_cast hD'
  have hle := Real.log_le_log hp (show (a n : ℝ) ≤ n by exact_mod_cast han)
  constructor
  · apply (le_div_iff₀ ln).mpr
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ ln.ne']
    linarith [Nat.lt_floor_add_one (Real.log (a n))]
  · apply (div_le_iff₀ ln).mpr
    have he : (Real.sqrt (Real.log n))⁻¹ * Real.log n = Real.sqrt (Real.log n) := by
      nth_rw 2 [← Real.sq_sqrt ln.le]
      rw [pow_two, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 ln).ne', one_mul]
    rw [add_mul, add_mul, he, mul_assoc, inv_mul_cancel₀ ln.ne']
    linarith [Nat.floor_le hlog, Nat.floor_le (Real.sqrt_nonneg (Real.log (a n))),
      Real.sqrt_le_sqrt hle]
#print axioms blockEstimate
end GapsApp

import Q484.Quant.DiscHeightStation
import Q484.Scales.CriterionBudget

namespace Q484.Quant
open Q484.Scales Q484.Local NumberField Filter

theorem disc_node_envelope {V F : Type*} [Field F] [NumberField F]
    {g : ℕ} {H : ℝ} (hH : 0 ≤ H) (hg : (g : ℝ) ≤ Real.exp H) (n : V → Fin g) :
    jointEnvelope (K := F) (fun z => ∃ x, ((n x).val : F) = z) H := by
  refine ⟨fun _ => 0, fun _ => H, fun _ => le_rfl, fun _ => hH, ?_, ?_, ?_⟩
  · rintro v _ ⟨x, rfl⟩
    rw [Real.exp_zero]
    exact (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
      (by simp) (map_one v)
  · rintro v _ ⟨x, rfl⟩
    rw [map_natCast, Complex.norm_natCast]
    exact le_trans (Nat.cast_le.mpr (n x).isLt.le) hg
  · intro s
    simp only [coefficientCost, zero_div, Finset.sum_const_zero, zero_add,
      ← Finset.sum_mul, infinite_weight_normalized, one_mul, le_refl]

/-- Uniform in the field, grid length and coordinate set. -/
theorem disc_node_height {m D : ℕ → ℕ} (h : PaperScale m D) (d : ℕ)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in atTop, ∀ {V F : Type} [Field F] [NumberField F] {g : ℕ}, g ≤ m i ^ d →
      ∀ n : V → Fin g,
        jointEnvelope (K := F) (fun z => ∃ x, ((n x).val : F) = z) (smoothR (m i)^c) := by
  filter_upwards [h.m_top.eventually (grid_size (k := 1) one_pos d),
    (h.U_R 1 1 hc).def one_pos] with i hs hu
  intro V F _ _ g hg n
  have hp := Real.rpow_nonneg (smoothR_pos (m i)).le c
  have hU : (auxU 1 (m i) : ℝ) ≤ smoothR (m i)^c := by
    simpa only [Real.norm_eq_abs, Real.rpow_one, one_mul, abs_of_nonneg hp,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hu
  apply disc_node_envelope hp _ n
  calc
    (g : ℝ) ≤ (2 : ℝ)^(auxU 1 (m i)) := by exact_mod_cast hg.trans hs
    _ ≤ Real.exp (smoothR (m i)^c) := by
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
        ((Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num))).trans hU

open Q484.Tensor Q484.Readout Q484.Smooth Module MvPolynomial
open scoped Classical

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem disc_height_station_nat {V : Type} [Fintype V] {m D : ℕ → ℕ} (h : PaperScale m D)
    {l : ℕ} (hl : 0 < l) {α a : ℝ} (hα : 0 < α) (hαa : α ≤ a) (k e exponent : ℕ) (B C : ℝ)
    :
    ∀ᶠ i in atTop,
      ∀ {F : Type} [Field F] [NumberField F],
      (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m i ^ k : ℕ) : ℝ) ^ e →
      ∀ (places : Finset (Ideal (𝓞 F))) (t : ℕ), 0 < t →
      (t : ℝ) ≤ (auxU l (m i) : ℝ)^100 →
      ∀ (H rows N s g : ℕ), g ≤ m i ^ exponent →
      ∀ (term : Ideal (𝓞 F) → Matrix (sliceWords rows s × sliceEndpoint H rows N s)
          (sliceEndpoint H rows N s) (MvPolynomial V F))
        (d : ℕ) (Hc : ℝ),
      (d : ℝ) ≤ (m i : ℝ) * smoothR (m i)^C →
      Hc ≤ (m i : ℝ) * smoothR (m i)^C →
      (∀ v ∈ places, ∀ x y, (term v x y).totalDegree ≤ d) →
      (∀ v ∈ places, jointEnvelope (K := F) (fun z => ∃ x y b, (term v x y).coeff b = z) Hc) →
      ∀ radius b : ℝ, 1 ≤ radius → 1 ≤ b →
      ∀ v ∈ places, ∀ n : V → Fin g,
        ∀ ht : ∃ j, stationTensor t ((term v).map (eval (fun x => ((n x).val : F)))) j ≠ 0,
        discCost (shiftFraction (upperQ α (m i) (D i))
          (stationTensor t ((term v).map (eval (fun x => ((n x).val : F))))) ht) ≤
          precision ((a + α) / 2) (m i) (D i) * radius ^ (b - 1) := by
  filter_upwards [disc_height_station (V := V) h hl hα hαa k e B C (c := 1) zero_le_one,
    disc_node_height h exponent (c := 1) one_pos] with i hi hg
  intro F _ _ hf places t ht htu H rows N s g hsize term d Hc hd hC hdeg hcoeff
  exact hi hf places t ht htu H rows N s g term (fun _ _ j => (j.val : F)) d Hc _
    hd hC le_rfl hdeg hcoeff (fun _ _ n => hg hsize n)

end Q484.Quant

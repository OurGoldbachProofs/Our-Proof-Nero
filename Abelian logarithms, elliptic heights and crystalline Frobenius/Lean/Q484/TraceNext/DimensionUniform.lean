import Q484.TraceNext.Dimension

namespace Q484.TraceNext
open Q484.Tensor Q484.Scales Real Filter Asymptotics
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- Lines 713–735. The excess and the lower bound on the normalized gap
are independent of the node, rank of the lattice, and chosen basis.
The original state and register bounds use natural logs. -/
theorem uniform_rectangular_dimensions {M D : ℕ → ℕ} (h : PaperScale M D)
    {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) (b : ℕ) (C : ℝ)
    (error : ℕ → ℝ)
    (he : ∀ c : ℝ, 0 < c → error =o[atTop] (fun i => (auxU k (M i) : ℝ)^(-c))) :
    let U := fun i => (auxU k (M i) : ℝ)
    ∃ δ g : ℕ → ℝ,
      (∀ c : ℝ, 0 < c → δ =o[atTop] (fun i => U i ^ (-c))) ∧
      Tendsto g atTop atTop ∧
      ∀ᶠ i in atTop, ∀ {w n : ℕ} (x : Fin w → Fin b → ℤ) {t volume A H d s original : ℝ},
        0 < w → w ≤ b → (∀ j, x j ≠ 0) → 0 ≤ t → 0 < volume →
        (D i : ℝ) ^ (η + t * (w:ℝ)) * (∏ j, ‖x j‖) ≤ volume →
        1 ≤ (n:ℝ) → (n:ℝ) ≤ U i → 0 < A → 0 < H → 0 < original →
        log original ≤ s * log 2 + log d + error i →
        log d + log H + error i ≤ (n:ℝ) * (C * log (smoothR (M i))) →
        let Q := ((∏ j, sideMultiplier (fun l => ‖x l‖) (D i : ℝ) t η j : ℕ) : ℝ)
        let I := (⌈volume / Q⌉₊ : ℝ)^n
        A * I * H ≤ original * (((⌈volume / Q⌉₊ : ℝ) * Q) / volume)^n →
        logb 2 (A * I * H) ≤ s + logb 2 d + δ i ∧
        g i ≤ (s - logb 2 A - 2 * logb 2 H) / logb 2 (U i) := by
  intro U
  let G := fun i => η / 2 * log (D i : ℝ) - b
  obtain ⟨hpad,hg,hs⟩ := dimension_scales h hk hη b C
  refine ⟨fun i => (log 2)⁻¹ * (error i + U i * exp (-G i)),
    fun i => (G i / 2) / log (U i),
    fun c hc => ((he c hc).add (hpad c)).const_mul_left _, hg, ?_⟩
  have hu : Tendsto U atTop atTop := tendsto_natCast_atTop_atTop.comp ((U_top hk).comp h.m_top)
  filter_upwards [hs, hu.eventually (eventually_gt_atTop 1),
    h.D_top.eventually (eventually_ge_atTop 1)] with i hs' hu' hd
  intro w n x t volume A H d s original hw hwb hx ht hv budget hn hnU ha hh ho hsize haux Q I hcount
  have hd' : 1 ≤ (D i : ℝ) := by exact_mod_cast hd
  obtain ⟨hrep,hq,hQ⟩ := gain_rectangle x n hw hx hd' ht hη.le hv budget
  have hgap : G i ≤ η / 2 * log (D i : ℝ) - w :=
    sub_le_sub_left (Nat.cast_le.mpr hwb) _
  have hi : 0 < I := pow_pos (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (div_pos hv hq))) _
  obtain ⟨hvol,hsave⟩ := rectangle_dimension ha hi hh ho hq hv hn hnU hs'.2
    (hQ.trans (neg_le_neg hgap)) hsize hcount
    ((mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n)).trans hrep)
    (haux.trans (mul_le_mul_of_nonneg_left hs'.1 (Nat.cast_nonneg n)))
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  constructor
  · unfold logb
    refine (div_le_div_of_nonneg_right hvol h₂.le).trans ?_
    rw [add_div, add_div, mul_div_cancel_right₀ _ h₂.ne', inv_mul_eq_div]
  · unfold logb
    refine (div_le_div_of_nonneg_right hsave (log_pos hu').le).trans ?_
    exact le_of_eq (by field_simp [h₂.ne', (log_pos hu').ne'])

end Q484.TraceNext

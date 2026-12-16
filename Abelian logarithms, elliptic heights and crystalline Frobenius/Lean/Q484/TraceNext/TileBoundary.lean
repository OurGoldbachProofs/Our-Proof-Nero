import Q484.Scales.Absorption
import Q484.Tensor.Sides
import Q484.Compression.Tile
import Q484.Compression.Boundary

namespace Q484.TraceNext
open Q484.Tensor Q484.Scales Q484.Compression Filter

set_option maxHeartbeats 1800000 in
/-- Section 2.3, lines 569–577 and 708–715. Both the incomplete rectangle
and all the signed faces are charged, with an arbitrary power of R.
The shifts may depend on the basis, level, selection and letter. -/
theorem tileBoundary {m D : ℕ → ℕ} (h : PaperScale m D) {w : ℕ} (hw : 0 < w)
    {η : ℝ} (hη : 0 < η) (C L : ℝ) :
    ∀ᶠ i in atTop, ∀ {b : ℕ} (x : Fin w → Fin b → ℤ) (d N : ℕ) (t : ℝ)
      (δ : Fin w → ℤ), (∀ j, x j ≠ 0) → 0 < d → 0 < N → 0 ≤ t →
      (D i:ℝ)^(η + t*(w:ℝ)) * (∏ j, ‖x j‖) ≤ (d:ℝ) →
      (∀ j, ((δ j).natAbs:ℝ) ≤ (N:ℝ)*‖x j‖*(D i:ℝ)^t*smoothR (m i)^C) →
      let q := sideMultiplier (fun j => ‖x j‖) (D i) t η
      (∀ j, 0 < q j) ∧
      smoothR (m i)^L * (((∏ j, q j : ℕ):ℝ) / d +
        ∑ j, ((δ j).natAbs:ℝ) / (N * q j : ℕ)) ≤ 1 := by
  filter_upwards [h.D_top.eventually (eventually_ge_atTop 1),
    h.absorb 1 (((w:ℝ)+1)*2^w) 0 L (show 0 < η/2 by positivity),
    h.absorb 1 ((w:ℝ)+1) 0 (L+C) (show 0 < η/(2*(w:ℝ)) by positivity)]
    with i hdi hq hf
  intro b x d N t δ hx hd hn ht hb hδ q
  let R := smoothR (m i)
  have hr : 0 < R := smoothR_pos _
  have hD : (1:ℝ) ≤ D i := by exact_mod_cast hdi
  have hD0 := zero_lt_one.trans_le hD
  have hpos : ∀ j, 0 < q j :=
    side_multiplier_pos (fun j => integral_side_norm_ge_one (x j) (hx j)) hD ht hη.le
  refine ⟨hpos, ?_⟩
  simp only [Real.rpow_zero, mul_one] at hq hf
  rw [Real.rpow_add hr] at hf
  have prod := integral_side_product_le x hw hx hD ht hη.le hb
  rw [neg_div,Real.rpow_neg hD0.le,← div_eq_mul_inv,le_div_iff₀
    (Real.rpow_pos_of_pos hD0 _)] at prod
  have hmain : ((w:ℝ)+1)*R^L * (((∏ j, q j : ℕ):ℝ) / d) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr hd : (0:ℝ)<d),one_mul]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^w)
    calc
      _ = (((w:ℝ)+1)*2^w*R^L) * ((∏ j, q j : ℕ):ℝ) := by ring
      _ ≤ (D i:ℝ)^(η/2) * ((∏ j, q j : ℕ):ℝ) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      _ ≤ _ := by rw [mul_comm]; exact prod
  have face (j : Fin w) :
      ((w:ℝ)+1)*R^L * (((δ j).natAbs:ℝ) / (N*q j : ℕ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hn (hpos j)) :
      (0:ℝ) < (N*q j : ℕ)),one_mul,Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left (hδ j) (by positivity :
      0 ≤ ((w:ℝ)+1)*R^L)).trans ?_
    change ((w:ℝ)+1)*R^L * ((N:ℝ)*‖x j‖*(D i:ℝ)^t*R^C) ≤ _
    calc
      _ = (N:ℝ)*‖x j‖*(D i:ℝ)^t * (((w:ℝ)+1)*(R^L*R^C)) := by ring
      _ ≤ (N:ℝ)*‖x j‖*(D i:ℝ)^t * (D i:ℝ)^(η/(2*(w:ℝ))) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
      _ ≤ _ := by
        rw [mul_assoc,← Real.rpow_add hD0,mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (side_scale_le (fun j => ‖x j‖) (D i) t η j) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (w:ℝ)+1)
  rw [← mul_assoc,mul_add,Finset.mul_sum,mul_one]
  conv_rhs => rw [add_comm]
  refine add_le_add hmain ?_
  exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ => face j)).trans (by simp)

/-- Transfer the estimate to actual matrices. Only the columns specified
in paddedExceptions may differ. -/
theorem tileRank {w d N : ℕ} (q : Fin w → ℕ) (δ : Fin w → ℤ)
    (hd : 0 < d) (hn : 0 < N) (hq : ∀ j, 0 < q j)
    {W : ℝ} (hw : 0 ≤ W)
    (hc : W * (((∏ j, q j : ℕ):ℝ) / d +
      ∑ j, ((δ j).natAbs:ℝ) / (N * q j : ℕ)) ≤ 1)
    {I K : Type*} [Field K]
    (A B : Matrix I (Fin (tileRows d (∏ j, q j)) × faceBox (fun j => N*q j)) K)
    (agree : ∀ j ∉ paddedExceptions (fun i => N*q i) δ (tileRows d (∏ i, q i)),
      ∀ i, A i j = B i j) :
    W * (((A-B).rank:ℝ) /
      Fintype.card (Fin (tileRows d (∏ i, q i)) × faceBox (fun i => N*q i))) ≤ 1 := by
  let Q := ∏ i, q i
  have hcov := tileRows_cover d Q (Finset.prod_pos fun i _ => hq i)
  have hr : 0 < tileRows d Q := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,zero_mul] at hcov
    omega
  have hlast : 1 / (tileRows d Q:ℝ) ≤ (Q:ℝ) / d := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hd),one_mul,mul_comm]
    exact_mod_cast hcov
  exact (mul_le_mul_of_nonneg_left
    ((padded_rank_fraction _ δ _ (fun j => Nat.mul_pos hn (hq j)) hr A B agree).trans
      (add_le_add hlast le_rfl)) hw).trans hc

/-- Uniform in the rank of the saturated lattice. The value of L may
include the cost of summing over selections and letters. -/
theorem uniformTileBoundary {m D : ℕ → ℕ} (h : PaperScale m D) (b : ℕ)
    {η : ℝ} (hη : 0 < η) (C L : ℝ) :
    ∀ᶠ i in atTop, ∀ w : ℕ, 0 < w → w ≤ b →
      ∀ (x : Fin w → Fin b → ℤ) (d N : ℕ) (t : ℝ)
      (δ : Fin w → ℤ), (∀ j, x j ≠ 0) → 0 < d → 0 < N → 0 ≤ t →
      (D i:ℝ)^(η + t*(w:ℝ)) * (∏ j, ‖x j‖) ≤ (d:ℝ) →
      (∀ j, ((δ j).natAbs:ℝ) ≤ (N:ℝ)*‖x j‖*(D i:ℝ)^t*smoothR (m i)^C) →
      let q := sideMultiplier (fun j => ‖x j‖) (D i) t η
      (∀ j, 0 < q j) ∧
      smoothR (m i)^L * (((∏ j, q j : ℕ):ℝ) / d +
        ∑ j, ((δ j).natAbs:ℝ) / (N * q j : ℕ)) ≤ 1 := by
  have allRanks := eventually_all.mpr (fun j : Fin b =>
    tileBoundary h (Nat.succ_pos j.val) hη C L)
  filter_upwards [allRanks] with i hi
  rintro (_|w) hw hb
  · omega
  exact hi ⟨w, by omega⟩ (b := b)

end Q484.TraceNext

import Mathlib

namespace Q484.Smooth
open Finset

noncomputable section

/-- Doubling the phase sends the two jumps to integers. For bit j (starting
at one), M = 2^j. Include both endpoints to cover the wrap at zero. -/
def gridArc (N M k : ℕ) (δ : ℝ) : Finset ℕ :=
  (range N).filter fun i => |(M : ℝ) * (i / (N : ℝ)) - k| ≤ 2 * δ

def exceptionalGrid (N M : ℕ) (δ : ℝ) : Finset ℕ :=
  (range (M + 1)).biUnion fun k => gridArc N M k δ

theorem gridArc_card (N M k : ℕ) (δ : ℝ) (hN : 0 < N) (hM : 0 < M)
    (hδ : 0 ≤ δ) :
    ((gridArc N M k δ).card : ℝ) ≤ 4 * δ * N / M + 1 := by
  let t := gridArc N M k δ
  change (t.card : ℝ) ≤ _
  by_cases ht : t.Nonempty
  · have span : t.min' ht ≤ t.max' ht := min'_le t _ (max'_mem t ht)
    have cover : t ⊆ Icc (t.min' ht) (t.max' ht) :=
      fun i hi => mem_Icc.mpr ⟨min'_le t i hi, le_max' t i hi⟩
    have hc := card_le_card cover
    rw [Nat.card_Icc] at hc
    have hc' : t.card + t.min' ht ≤ t.max' ht + 1 := by omega
    have hc'' : (t.card : ℝ) + t.min' ht ≤ (t.max' ht : ℝ) + 1 := by
      exact_mod_cast hc'
    have bounds (i : ℕ) (hi : i ∈ t) :
        |(M : ℝ) * (i / (N : ℝ)) - k| ≤ 2 * δ :=
      (mem_filter.mp hi).2
    have width : (t.max' ht : ℝ) - t.min' ht ≤ 4 * δ * N / M := by
      have hw : (M : ℝ) * ((t.max' ht : ℝ) / N) -
          M * ((t.min' ht : ℝ) / N) ≤ 4 * δ := by
        linarith only [(abs_le.mp (bounds _ (max'_mem t ht))).2,
          (abs_le.mp (bounds _ (min'_mem t ht))).1]
      rw [← mul_sub, ← sub_div, ← mul_div_assoc,
        div_le_iff₀ (by positivity : (0 : ℝ) < N)] at hw
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < M), mul_comm]
      exact hw
    linarith only [hc'', width]
  · rw [not_nonempty_iff_eq_empty.mp ht, card_empty, Nat.cast_zero]
    positivity

/-- Paper, lines 524–525. The grid is counted before any thinning. -/
theorem exceptionalGrid_card (N M : ℕ) (δ : ℝ) (hN : 0 < N) (hM : 0 < M)
    (hδ : 0 ≤ δ) :
    ((exceptionalGrid N M δ).card : ℝ) ≤ 8 * δ * N + 2 * M := by
  have hu : (exceptionalGrid N M δ).card ≤
      ∑ k ∈ range (M + 1), (gridArc N M k δ).card := card_biUnion_le
  calc
    _ ≤ ∑ k ∈ range (M + 1), ((gridArc N M k δ).card : ℝ) := by
      exact_mod_cast hu
    _ ≤ ∑ _k ∈ range (M + 1), (4 * δ * N / M + 1) :=
      sum_le_sum fun k _ => gridArc_card N M k δ hN hM hδ
    _ = ((M : ℝ) + 1) * (4 * δ * N / M + 1) := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ 2 * (M : ℝ) * (4 * δ * N / M + 1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h : (1 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    _ = _ := by
      have hp : (0 : ℝ) < M := by positivity
      field_simp
      ring

/-- The conclusion unfolds to Convolve.awayFromHalfJumps. Use D = 2^(j-1). -/
theorem gridAway_of_not_exceptional {N D i : ℕ} {δ : ℝ}
    (hi : i < N) (hD : 0 < D) (hout : i ∉ exceptionalGrid N (2 * D) δ) :
    let x := (D : ℝ) * (i / (N : ℝ))
    δ ≤ Int.fract x ∧ δ ≤ |Int.fract x - 1/2| ∧ Int.fract x ≤ 1 - δ := by
  let x := (D : ℝ) * (i / (N : ℝ))
  have hn : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have hx : 0 ≤ x := by unfold x; positivity
  have hlt : x < D := by
    apply mul_lt_of_lt_one_right (by positivity : (0 : ℝ) < D)
    exact (div_lt_one hn).mpr (by exact_mod_cast hi)
  have hfloor : (⌊x⌋ : ℝ) < D := (Int.floor_le x).trans_lt hlt
  have hfi : ⌊x⌋ < (D : ℤ) := by exact_mod_cast hfloor
  have hf0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
  have gap (r : ℕ) (hr : r ≤ 2) :
      2 * δ < |2 * Int.fract x - r| := by
    by_contra! bad
    apply hout
    refine mem_biUnion.mpr ⟨2 * ⌊x⌋.toNat + r, mem_range.mpr (by omega),
      mem_filter.mpr ⟨mem_range.mpr hi, ?_⟩⟩
    have hcast : (⌊x⌋.toNat : ℝ) = (⌊x⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hf0
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hcast]
    rw [show (2 : ℝ) * D * (i / (N : ℝ)) - (2 * (⌊x⌋ : ℝ) + r) =
      2 * Int.fract x - r by rw [Int.fract]; unfold x; ring]
    exact bad
  have h0 := gap 0 (by decide)
  have h1 := gap 1 (by decide)
  have h2 := gap 2 (by decide)
  rw [Nat.cast_zero, sub_zero] at h0
  rw [Nat.cast_one] at h1
  rw [Nat.cast_ofNat] at h2
  rw [abs_of_nonneg (by linarith [Int.fract_nonneg x] : 0 ≤ 2 * Int.fract x)] at h0
  rw [abs_of_nonpos (by linarith [Int.fract_lt_one x] : 2 * Int.fract x - 2 ≤ 0)] at h2
  rw [show 2 * Int.fract x - 1 = 2 * (Int.fract x - 1/2) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  change δ ≤ Int.fract x ∧ δ ≤ |Int.fract x - 1/2| ∧ Int.fract x ≤ 1 - δ
  exact ⟨by linarith, by linarith, by linarith⟩

end
end Q484.Smooth

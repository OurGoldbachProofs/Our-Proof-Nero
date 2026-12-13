import GapsAppResidueBase
import GapsAppResidueLog
import GapsAppResidueFraction
open Filter
open scoped Topology
namespace GapsApp

theorem gap_compare (k h : ℕ) (hk : 0 < k) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      (residueSlope k n + c ≤ residueSlope k (n+h) → residueGap k n < residueGap k (n+h)) ∧
      (residueSlope k (n+h) + c ≤ residueSlope k n → residueGap k (n+h) < residueGap k n) := by
  filter_upwards [residue_log h, large_root hc k] with n hl big
  obtain ⟨hn,le,up,ls,us⟩ := hl
  obtain ⟨lo,hi⟩ := gap_bounds k n hk hn
  obtain ⟨lo',hi'⟩ := gap_bounds k (n+h) hk (hn.trans le)
  obtain ⟨a,b⟩ := slope_bounds k (n+h) hk
  constructor
  · intro h'
    have cmp := mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg (Real.log n))
    have inc := mul_le_mul_of_nonneg_right ls a
    apply (Nat.cast_lt (α := ℝ)).mp
    linarith only [cmp,inc,big,hi,lo',le,Nat.cast_nonneg (α := ℝ) k]
  · intro h'
    have cmp := mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg (Real.log n))
    have inc := mul_le_mul_of_nonneg_right us a
    apply (Nat.cast_lt (α := ℝ)).mp
    linarith only [cmp,inc,big,lo,hi',up,b]

theorem residue_exists (k : ℕ) (hk : 0 < k) :
    ∃ D : ℕ → ℕ, (∀ n, 0 < D n) ∧
      Tendsto (fun n : ℕ => (D n : ℝ) / Real.log n) atTop (𝓝 1) ∧
      (∀ h : ℕ, 0 < h → ∀ᶠ n in atTop, D n ≠ D (n+h)) ∧
      (∀ h : ℕ, 0 < h → h < k → ∀ᶠ n in atTop, D n < D (n+h) ↔ n%k < (n+h)%k) := by
  refine ⟨residueGap k, fun _ => Nat.succ_pos _, residue_growth _ (4 * k) ?_, ?_, ?_⟩
  · filter_upwards [residue_log 1] with n h
    obtain ⟨lo,hi⟩ := gap_bounds k n hk h.1
    obtain ⟨a,b⟩ := slope_bounds k n hk
    have root := Real.sqrt_nonneg (Real.log n)
    exact ⟨(le_add_of_nonneg_right (mul_nonneg root a)).trans lo,
      by linarith only [hi,mul_le_mul_of_nonneg_left b root]⟩
  · intro h hh
    obtain ⟨c,hc,bound⟩ := frac_gap h hh
    filter_upwards [gap_compare k h hk (lt_min hc zero_lt_one)] with n cmp
    rcases lt_trichotomy (n%k) ((n+h)%k) with lt | eq | gt
    · exact (cmp.1 ((add_le_add le_rfl (min_le_right c 1)).trans (slope_order lt))).ne
    · have sep := bound n
      rw [abs_eq_max_neg] at sep
      rcases le_max_iff.mp sep with ha | ha
      · apply ne_of_lt
        apply cmp.1
        unfold residueSlope
        rw [eq]
        linarith [min_le_left c 1]
      · apply ne_of_gt
        apply cmp.2
        unfold residueSlope
        rw [eq]
        linarith [min_le_left c 1]
    · exact (cmp.2 ((add_le_add le_rfl (min_le_right c 1)).trans (slope_order gt))).ne'
  · intro h hh hs
    filter_upwards [gap_compare k h hk zero_lt_one] with n cmp
    exact ⟨fun lt => (lt_or_gt_of_ne (mod_shift_ne hh hs n)).resolve_right
       (fun gt => (cmp.2 (slope_order gt)).not_gt lt),fun lt => cmp.1 (slope_order lt)⟩
#print axioms residue_exists
end GapsApp

import MultBounds
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Multiples

def openCutoff (a b x : ℝ) : ℝ := if a < x ∧ x < b then 1 else 0
def openWeight (T x : ℝ) : ℝ :=
  openCutoff 1 2 x + 17/40 * openCutoff 1 (5/3) x + 23/40 * openCutoff 1 (3/2) x +
  1/20 * openCutoff (9/4) (5/2) x + 1/12 * openCutoff (20/3/5) (min T (27/4)/5) x

private theorem cutoff_ae_div (a b : ℝ) {m : ℕ} (hm : m ≠ 0) :
    ∀ᵐ y : ℝ ∂volume, openCutoff a b (y/m) = cutoff a b (y/m) := by
  filter_upwards [show ∀ᵐ y : ℝ ∂volume, y ≠ b*m from
    ae_iff.mpr (by simp)] with y hy
  have ne : y / (m : ℝ) ≠ b := fun h => hy ((div_eq_iff (by exact_mod_cast hm : (m:ℝ) ≠ 0)).mp h)
  simp only [openCutoff,cutoff,show y/(m:ℝ) < b ↔ y/(m:ℝ) ≤ b from ⟨fun h => h.le,fun h => lt_of_le_of_ne h ne⟩]

theorem openWeight_W_ae (T : ℝ) : W (openWeight T) =ᵐ[volume] W (weight T) := by
  have terms : ∀ᵐ y : ℝ ∂volume, ∀ m : ℕ,
      openWeight T (y/m)/m = weight T (y/m)/m := by
    rw [ae_all_iff]
    intro m
    by_cases hm : m = 0
    · simp [hm]
    filter_upwards [cutoff_ae_div 1 2 hm,cutoff_ae_div 1 (5/3) hm,
      cutoff_ae_div 1 (3/2) hm,cutoff_ae_div (9/4) (5/2) hm,
      cutoff_ae_div (20/3/5) (min T (27/4)/5) hm] with y ha hb hc hd he
    simp only [openWeight,weight,ha,hb,hc,hd,he]
  filter_upwards [terms] with y hy
  exact tsum_congr fun m => congrArg ENNReal.ofReal (hy m)

theorem original_weight {T : ℝ} (_h : 5 ≤ T) :
    ∀ᵐ y ∂volume, y ∈ Set.Ioo 1 T → 1 ≤ W (openWeight T) y := by
  filter_upwards [openWeight_W_ae T] with y h hy
  rw [h]
  exact large_bound hy.1 hy.2.le

theorem original_weight_full :
    ∀ᵐ y ∂volume, y ∈ Set.Ioi (1 : ℝ) → 1 ≤ W (openWeight (27/4)) y := by
  filter_upwards [openWeight_W_ae (27/4)] with y h hy
  rw [h]
  exact full_bound hy

#print axioms original_weight
#print axioms original_weight_full
end Multiples

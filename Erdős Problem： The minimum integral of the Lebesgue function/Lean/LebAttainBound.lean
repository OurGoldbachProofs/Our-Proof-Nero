import LebBase
open MeasureTheory Filter Set
open scoped Real BigOperators Topology
noncomputable section
namespace Leb
variable {n : ℕ}

/-- The denominator-free factors stay continuous even where two nodes collide. -/
def erasedProduct (x : Fin n → ℝ) (j : Fin n) (t : ℝ) :=
  ∏ k ∈ Finset.univ.erase j, (t - x k)

def numeratorIntegral (x : Fin n → ℝ) (j : Fin n) :=
  ∫ t in (-1 : ℝ)..1, |erasedProduct x j t|

theorem continuous_erasedProduct (j : Fin n) :
    Continuous (fun z : (Fin n → ℝ) × ℝ => erasedProduct z.1 j z.2) := by
  unfold erasedProduct
  exact continuous_finsetProd _ fun k _ =>
    continuous_snd.sub ((continuous_apply k).comp continuous_fst)

theorem continuous_numeratorIntegral (j : Fin n) :
    Continuous (fun x : Fin n → ℝ => numeratorIntegral x j) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t => |erasedProduct x j t|)
  exact (continuous_erasedProduct j).abs

theorem continuous_denominator (j : Fin n) :
    Continuous (fun x : Fin n → ℝ => |erasedProduct x j (x j)|) :=
  ((continuous_erasedProduct j).comp (continuous_id.prodMk (continuous_apply j))).abs

theorem numeratorIntegral_pos (x : Fin n → ℝ) (j : Fin n) :
    0 < numeratorIntegral x j := by
  have h : (-1 : ℝ) < 1 := by norm_num
  obtain ⟨t,ht,hn⟩ := (Set.Ioo_infinite h).exists_notMem_finite (Set.finite_range x)
  refine intervalIntegral.integral_pos h ?_ (fun _ _ => abs_nonneg _) ⟨t,Ioo_subset_Icc_self ht,?_⟩
  · exact ((continuous_erasedProduct j).comp
      (continuous_const.prodMk continuous_id)).abs.continuousOn
  · apply abs_pos.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    exact sub_ne_zero.mpr fun e => hn ⟨k,e.symm⟩

theorem denominator_pos {x : Fin n → ℝ} (hx : Function.Injective x) (j : Fin n) :
    0 < |erasedProduct x j (x j)| := by
  apply abs_pos.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  exact sub_ne_zero.mpr fun e => (Finset.mem_erase.mp hk).1 (hx e).symm

theorem integral_eq_sum_ratios (x : Fin n → ℝ) :
    integral x = ∑ j, numeratorIntegral x j / |erasedProduct x j (x j)| := by
  have repr : ∀ j t, |basis x j t| =
      |erasedProduct x j t| / |erasedProduct x j (x j)| := by
    intro j t
    simp only [basis,erasedProduct,Finset.prod_div_distrib,abs_div]
  unfold integral lebesgue
  simp only [repr]
  rw [intervalIntegral.integral_finsetSum (f := fun j t =>
      |erasedProduct x j t| / |erasedProduct x j (x j)|)]
  · simp only [intervalIntegral.integral_div, numeratorIntegral]
  · intro j _
    have ht : Continuous (fun t => |erasedProduct x j t|) :=
      ((continuous_erasedProduct j).comp (continuous_const.prodMk continuous_id)).abs
    exact (ht.div_const _).intervalIntegrable _ _

theorem continuousAt_integral {x : Fin n → ℝ} (hx : Function.Injective x) :
    ContinuousAt integral x := by
  rw [show (integral (n := n)) =
      (fun y => ∑ j, numeratorIntegral y j / |erasedProduct y j (y j)|) from
        funext integral_eq_sum_ratios]
  apply tendsto_finsetSum
  intro j _
  exact (continuous_numeratorIntegral j).continuousAt.div
    (continuous_denominator j).continuousAt (denominator_pos hx j).ne'

theorem numeratorIntegral_bound {x : Fin n → ℝ} (hx : Function.Injective x) (j : Fin n) :
    numeratorIntegral x j ≤ integral x * |erasedProduct x j (x j)| := by
  rw [integral_eq_sum_ratios, ← div_le_iff₀ (denominator_pos hx j)]
  exact Finset.single_le_sum (f := fun k =>
    numeratorIntegral x k / |erasedProduct x k (x k)|)
    (fun k _ => div_nonneg (numeratorIntegral_pos x k).le (abs_nonneg _))
    (Finset.mem_univ j)
#print axioms continuousAt_integral
#print axioms numeratorIntegral_bound
end Leb

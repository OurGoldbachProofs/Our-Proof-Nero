import Q484.Local.CoefficientHeight
import Q484.Local.RowMaximum

open NumberField Module Q484.Local
namespace Q484.AddChange
noncomputable section

variable {F I : Type*} [Field F] [Fintype I] (x : I → F)

def size (v : AbsoluteValue F ℝ) : ℝ :=
  ⨆ i : Option I, v (i.elim 1 x)

theorem one_le_size (v : AbsoluteValue F ℝ) : 1 ≤ size x v := by
  exact (map_one v).symm.le.trans
    (le_ciSup (Set.finite_range (fun i : Option I => v (i.elim 1 x))).bddAbove none)

theorem le_size (v : AbsoluteValue F ℝ) (j : I) : v (x j) ≤ size x v :=
  le_ciSup (Set.finite_range (fun i : Option I => v (i.elim 1 x))).bddAbove (some j)

def logSize (v : AbsoluteValue F ℝ) : ℝ := Real.log (size x v)

theorem logSize_nonneg (v : AbsoluteValue F ℝ) : 0 ≤ logSize x v :=
  Real.log_nonneg (one_le_size x v)

variable [NumberField F]

def affineHeight : ℝ :=
  Height.logHeight (fun i : Option I => i.elim 1 x) / finrank ℚ F

theorem size_finite : (fun v : FinitePlace F => size x v.1).HasFiniteMulSupport := by
  let z : Fin 1 → I → F := fun _ => x
  apply (rowMf_finite z).subset
  intro v hv
  change size x v.1 ≠ 1 at hv
  change rowMf z v ≠ 1
  intro he
  apply hv
  refine le_antisymm ?_ (one_le_size x v.1)
  apply ciSup_le
  intro i
  cases i with
  | none => exact (map_one v.1).le
  | some j => exact (rowMaximum_le z v 0 j).trans he.le

theorem cost_eq_affineHeight (s : Finset (FinitePlace F))
    (hs : ∀ v : FinitePlace F, v ∉ s → size x v.1 = 1) :
    coefficientCost s (fun v => logSize x v.1) (fun v => logSize x v.1) = affineHeight x := by
  have hx : (fun i : Option I => i.elim 1 x) ≠ 0 := fun h =>
    one_ne_zero (α := F) (congrFun h none)
  have hprod : (∏ᶠ v : FinitePlace F, size x v.1) = ∏ v ∈ s, size x v.1 := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    exact Classical.byContradiction fun h => hv (hs v h)
  have hpos (v : AbsoluteValue F ℝ) : size x v ≠ 0 :=
    (zero_lt_one.trans_le (one_le_size x v)).ne'
  unfold affineHeight
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  change _ = Real.log ((∏ v : InfinitePlace F, size x v.1 ^ v.mult) *
      ∏ᶠ v : FinitePlace F, size x v.1) / finrank ℚ F
  rw [hprod, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hpos v.1))
    (Finset.prod_ne_zero_iff.mpr fun v _ => hpos v.1),
    Real.log_prod (fun v _ => pow_ne_zero _ (hpos v.1)), Real.log_prod (fun v _ => hpos v.1),
    add_div, Finset.sum_div, Finset.sum_div, add_comm]
  simp only [coefficientCost, logSize, Real.log_pow, div_mul_eq_mul_div]

theorem cost_le_affineHeight (s : Finset (FinitePlace F)) :
    coefficientCost s (fun v => logSize x v.1) (fun v => logSize x v.1) ≤ affineHeight x := by
  classical
  let t := s ∪ (size_finite x).toFinset
  have ht (v : FinitePlace F) (hv : v ∉ t) : size x v.1 = 1 := by
    by_contra h
    exact hv (Finset.mem_union_right _ (Set.Finite.mem_toFinset _ |>.mpr h))
  rw [← cost_eq_affineHeight x t ht]
  unfold coefficientCost
  refine add_le_add ?_ le_rfl
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
    (fun v _ _ => div_nonneg (logSize_nonneg x v.1) (by positivity))

end
end Q484.AddChange

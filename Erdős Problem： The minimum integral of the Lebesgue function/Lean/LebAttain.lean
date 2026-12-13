import LebAttainBound
open MeasureTheory Set
open scoped Real BigOperators
noncomputable section
namespace Leb
variable {n : ℕ}

/-- Clearing denominators before closing the sublevel set rules out coincident nodes. -/
def feasibleHull (n : ℕ) (c : ℝ) : Set (Fin n → ℝ) :=
  Icc (fun _ => (-1 : ℝ)) (fun _ => 1) ∩
    ⋂ j : Fin n, {x | numeratorIntegral x j ≤ c * |erasedProduct x j (x j)|}

theorem isCompact_feasibleHull (n : ℕ) (c : ℝ) : IsCompact (feasibleHull n c) :=
  isCompact_Icc.inter_right (isClosed_iInter fun j =>
    isClosed_le (continuous_numeratorIntegral j) (continuous_const.mul (continuous_denominator j)))

theorem good_of_mem_feasibleHull {x : Fin n → ℝ} {c : ℝ} (hx : x ∈ feasibleHull n c) :
    Good x := by
  refine ⟨?_,fun j => ⟨hx.1.1 j,hx.1.2 j⟩⟩
  intro i j he
  by_contra ne
  have zero : erasedProduct x i (x i) = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ j⟩)
      (sub_eq_zero.mpr he)
  have h : numeratorIntegral x i ≤ c * |erasedProduct x i (x i)| :=
    mem_iInter.mp hx.2 i
  rw [zero,abs_zero,mul_zero] at h
  exact (numeratorIntegral_pos x i).not_ge h

theorem mem_feasibleHull_of_le {x : Fin n → ℝ} (hx : Good x) {c : ℝ} (h : integral x ≤ c) :
    x ∈ feasibleHull n c := by
  refine ⟨⟨fun j => (hx.2 j).1,fun j => (hx.2 j).2⟩,mem_iInter.mpr fun j => ?_⟩
  exact (numeratorIntegral_bound hx.1 j).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))

theorem minimum_attained_of_good {z : Fin n → ℝ} (hz : Good z) :
    ∃ x : Fin n → ℝ, Good x ∧ integral x = minimum n := by
  have hz' := mem_feasibleHull_of_le hz le_rfl
  have cont : ContinuousOn integral (feasibleHull n (integral z)) :=
    fun _ hx => (continuousAt_integral (good_of_mem_feasibleHull hx).1).continuousWithinAt
  obtain ⟨x,hx,least⟩ :=
    (isCompact_feasibleHull n (integral z)).exists_isMinOn ⟨z,hz'⟩ cont
  have gx := good_of_mem_feasibleHull hx
  refine ⟨x,gx,Eq.symm (IsLeast.csInf_eq ⟨⟨x,gx,rfl⟩,?_⟩)⟩
  rintro _ ⟨y,hy,rfl⟩
  rcases le_total (integral y) (integral z) with h | h
  · exact least (mem_feasibleHull_of_le hy h)
  · exact le_trans (least hz') h
theorem minimum_attained (n : ℕ) :
    ∃ x : Fin n → ℝ, Good x ∧ integral x = minimum n := by
  let e := Set.Infinite.natEmbedding (Ioo (-1 : ℝ) 1)
    (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1))
  apply minimum_attained_of_good (z := fun j => (e j.val).val)
  exact ⟨fun _ _ h => Fin.ext (e.injective (Subtype.ext h)),
    fun j => Ioo_subset_Icc_self (e j.val).property⟩
#print axioms minimum_attained
end Leb

import Q484.Projection.ProjectiveChartRing

open MvPolynomial
namespace Q484.Projection
noncomputable section

variable {ι F : Type*} [Field F] (i : ι)

/-- The degree-d homogenization in the coordinate omitted on the standard chart. -/
def chartHomogenize (p : MvPolynomial {j : ι // j ≠ i} F) (d : ℕ) :
    MvPolynomial ι F :=
  ∑ m ∈ Finset.range (p.totalDegree + 1),
    rename Subtype.val (homogeneousComponent m p) * X i ^ (d - m)

theorem chartHomogenize_homogeneous (p : MvPolynomial {j : ι // j ≠ i} F)
    {d : ℕ} (hd : p.totalDegree ≤ d) :
    (chartHomogenize i p d).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro m hm
  have hmd := (Nat.le_of_lt_succ (Finset.mem_range.mp hm)).trans hd
  have hr : (rename Subtype.val (homogeneousComponent m p)).IsHomogeneous m :=
    (homogeneousComponent_isHomogeneous m p).rename_isHomogeneous
  simpa only [Nat.add_sub_of_le hmd] using hr.mul (isHomogeneous_X_pow i (d - m))

theorem chartHomogenize_specialize
    (s : MvPolynomial ι F →+* MvPolynomial {j : ι // j ≠ i} F)
    (hc : ∀ a, s (C a) = C a) (hi : s (X i) = 1)
    (hj : ∀ j : {j : ι // j ≠ i}, s (X j.val) = X j)
    (p : MvPolynomial {j : ι // j ≠ i} F) (d : ℕ) :
    s (chartHomogenize i p d) = p := by
  have h (q : MvPolynomial {j : ι // j ≠ i} F) : s (rename Subtype.val q) = q := by
    induction q using MvPolynomial.induction_on with
    | C a => rw [rename_C, hc]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | mul_X x j hx => rw [map_mul, map_mul, hx, rename_X, hj]
  simp only [chartHomogenize, map_sum, map_mul, h, map_pow, hi, one_pow, mul_one]
  exact sum_homogeneousComponent p

theorem exists_chartHomogenize [DecidableEq ι]
    (p : MvPolynomial {j : ι // j ≠ i} F) :
    ∃ q : MvPolynomial ι F, q.IsHomogeneous p.totalDegree ∧
      eval₂Hom C (fun j => if h : j = i then 1 else X ⟨j, h⟩) q = p := by
  refine ⟨chartHomogenize i p p.totalDegree, chartHomogenize_homogeneous i p le_rfl, ?_⟩
  apply chartHomogenize_specialize
  · intro a
    rw [eval₂Hom_C]
  · simp
  · intro j
    rw [eval₂Hom_X', dite_eq_right j.property]

namespace ProjectiveChart
open scoped Classical

theorem specialize_chartHomogenize {ι F : Type} [Field F] (i : ι) (p : poly F i) (d : ℕ) :
    specialize F i (chartHomogenize i p d) = p := by
  refine chartHomogenize_specialize i _ ?_ (specialize_self F i) ?_ p d
  · intro a
    rw [specialize, eval₂Hom_C]
  · intro j
    rw [specialize, eval₂Hom_X', dite_eq_right j.property]

theorem exists_homogeneous_specialize {ι F : Type} [Field F] (i : ι) (p : poly F i)
    {d : ℕ} (hd : p.totalDegree ≤ d) :
    ∃ q : MvPolynomial ι F, q.IsHomogeneous d ∧ specialize F i q = p :=
  ⟨chartHomogenize i p d, chartHomogenize_homogeneous i p hd,
    specialize_chartHomogenize i p d⟩

end ProjectiveChart

end
end Q484.Projection

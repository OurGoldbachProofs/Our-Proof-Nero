import Q473Plus.Exact.Diagonal
import Q473Plus.Exact.Comparison

namespace Q473Plus.Exact
open Matrix
variable {p : ℕ} [Fact p.Prime] {ι κ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem diagonalMinimum (e : ι → ℤ) (f : κ ↪ ι)
    (least : ∀ g : κ ↪ ι, (∑ i, e (f i)) ≤ ∑ i, e (g i)) :
    minorMinimum κ (diagonal (fun i => (p : ℚ_[p]) ^ e i)) (∑ i, (e (f i) : ℚ)) := by
  let d := fun i => (p : ℚ_[p]) ^ e i
  have pn : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have prod (g : κ → ι) (t : Finset κ) : (∏ i ∈ t, d (g i)) =
      (p : ℚ_[p]) ^ (∑ i ∈ t, e (g i)) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ pn]
  constructor
  · refine ⟨(f,f),?_⟩
    change ((diagonal d).submatrix f f).det ≠ 0 ∧
      (((diagonal d).submatrix f f).det.valuation : ℚ) = _
    rw [principalDiagonal d f f.injective,prod,Padic.valuation_zpow,
      Padic.valuation_p,mul_one,Int.cast_sum]
    exact ⟨zpow_ne_zero _ pn,rfl⟩
  · rintro ⟨u,v⟩ hn
    change ((diagonal d).submatrix u v).det ≠ 0 at hn
    have inj : Function.Injective v := by
      intro i j hij
      by_contra h
      exact hn (Matrix.det_zero_of_column_eq h (fun k => by simp [hij]))
    have h := diagonalMinorNorm d u v
    rw [prod,Padic.norm_eq_zpow_neg_valuation hn,
      Padic.norm_eq_zpow_neg_valuation (zpow_ne_zero _ pn),
      Padic.valuation_zpow,Padic.valuation_p,mul_one,
      zpow_le_zpow_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt :
        (1:ℝ) < p),neg_le_neg_iff] at h
    change (∑ i, (e (f i) : ℚ)) ≤ (((diagonal d).submatrix u v).det.valuation : ℚ)
    rw [← Int.cast_sum]
    exact_mod_cast (least ⟨v,inj⟩).trans h

end Q473Plus.Exact

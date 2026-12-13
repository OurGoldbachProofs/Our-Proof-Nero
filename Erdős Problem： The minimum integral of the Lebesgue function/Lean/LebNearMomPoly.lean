import Mathlib
open Polynomial Finset
namespace Leb
variable {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → ℂ}

theorem simpleFraction (hu : Function.Injective u) (f : Polynomial ℂ)
    (hf : f.degree < (Fintype.card ι : WithBot ℕ)) (z : ℂ) (hz : ∀ i, z ≠ u i) :
    f.eval z / (∏ i, (z - u i)) =
      ∑ i, f.eval (u i) / ((z - u i) * ∏ j ∈ univ.erase i, (u i-u j)) := by
  have e := Lagrange.eq_interpolate (s := univ) hu.injOn (f := f) (by simpa using hf)
  have az := congrArg (Polynomial.eval z) e
  rw [Lagrange.eval_interpolate_not_at_node _ (fun i _ => hz i), Lagrange.eval_nodal] at az
  have hn : (∏ i, (z - u i)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hz i)
  rw [az,mul_div_cancel_left₀ _ hn]
  refine sum_congr rfl fun i _ => ?_
  rw [Lagrange.nodalWeight,prod_inv_distrib,div_eq_mul_inv,mul_inv]
  ring

theorem ratioFraction (hu : Function.Injective u) (v : ι → ℂ) (z : ℂ)
    (hz : ∀ i, z ≠ u i) :
    (∏ i, (z - v i)) / (∏ i, (z - u i)) =
      1 + ∑ i, (∏ j, (u i - v j)) / ((z - u i) * ∏ j ∈ univ.erase i, (u i-u j)) := by
  have lt := degree_sub_lt_right
    (p := Lagrange.nodal univ v) (q := Lagrange.nodal univ u)
    (by rw [Lagrange.degree_nodal,Lagrange.degree_nodal])
    (Lagrange.nodal_ne_zero)
    (by rw [Lagrange.nodal_monic.leadingCoeff,Lagrange.nodal_monic.leadingCoeff])
  rw [Lagrange.degree_nodal,card_univ] at lt
  have e := simpleFraction hu _ lt z hz
  simp only [eval_sub,Lagrange.eval_nodal_at_node (mem_univ _),sub_zero] at e
  simp only [Lagrange.eval_nodal] at e
  have hn : (∏ i, (z - u i)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hz i)
  rw [sub_div,div_self hn] at e
  rw [← e]; ring
end Leb

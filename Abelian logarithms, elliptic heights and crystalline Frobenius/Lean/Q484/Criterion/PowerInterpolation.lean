import Q484.Criterion.Interpolation

namespace Q484.Criterion

open Polynomial

/-- The full tensor power, including repeated coordinates, interpolates
from a common list of nonzero nodes. -/
theorem interpolatePower {J : Type*} (p : J → ℂ[X]) (e n : ℕ)
    (hp : ∀ j, (p j).natDegree ≤ e) :
    ∃ v c : Fin (n * e + 1) → ℂ, (∀ i, v i ≠ 0) ∧
      ∀ x : Fin n → J, (∏ j, (p (x j)).eval 0) =
        ∑ i, c i * ∏ j, (p (x j)).eval (v i) := by
  let v : Fin (n * e + 1) → ℂ := fun i => (i.val : ℂ) + 1
  have hv : Function.Injective v := by
    intro i j hij
    apply Fin.ext
    exact_mod_cast add_right_cancel (show (i.val : ℂ) + 1 = j.val + 1 from hij)
  refine ⟨v, fun i => (Lagrange.basis Finset.univ v i).eval 0, ?_, ?_⟩
  · intro i
    unfold v
    exact_mod_cast (Nat.succ_ne_zero i.val)
  intro x
  have hdeg : (∏ j, p (x j)).natDegree ≤ n * e := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp (x j))).trans
      (by simp)
  have hlt : (∏ j, p (x j)).degree < (Finset.univ : Finset (Fin (n * e + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hdeg)
  have he := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hv.injOn hlt)
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
    eval_prod, mul_comm] using he

/-- The external sum inequality is needed only on the displayed finite
decompositions. The cost at zero then has no interpolation overhead. -/
theorem costAtZero {J : Type*} (p : J → ℂ[X]) (e : ℕ)
    (hp : ∀ j, (p j).natDegree ≤ e)
    (P : (J → ℂ) → ℝ) (base D : ℝ) (hD : 0 ≤ D)
    (main : ∀ a : ℂ, a ≠ 0 → P (fun j => (p j).eval a) ≤ base)
    (sumBound : ∀ n : ℕ, 0 < n → ∀ v c : Fin (n * e + 1) → ℂ,
      (∀ i, P (fun j => (p j).eval (v i)) ≤ base) →
      (∀ x : Fin n → J, (∏ j, (p (x j)).eval 0) =
        ∑ i, c i * ∏ j, (p (x j)).eval (v i)) →
      (n : ℝ) * P (fun j => (p j).eval 0) ≤
        n * base + D * Real.log ((n : ℝ) * e + 1)) :
    P (fun j => (p j).eval 0) ≤ base := by
  apply removeInterpolationCost _ _ D e hD
  intro n hn
  obtain ⟨v, c, hv, he⟩ := interpolatePower p e n hp
  exact sumBound n hn v c (fun i => main _ (hv i)) he

end Q484.Criterion

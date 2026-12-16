import Q484.Smooth.MultiJet

namespace Q484.Smooth
open MvPolynomial
noncomputable section
variable {d J : ℕ}

def simplexBinom (p : MvPolynomial (Fin d) ℂ) (n : ℕ) :=
  C ((n.factorial : ℂ)⁻¹) * ∏ k ∈ Finset.range n, (p - C (k : ℂ))

def simplexBasis (b : JetIndex d J) : MvPolynomial (Fin d) ℂ :=
  (∏ i, simplexBinom (X i) (b.val i)) *
    simplexBinom (C ((J-1 : ℕ) : ℂ) - ∑ i, X i) (J-1-jetDegree b.val)

private theorem simplexBinom_diag (p : MvPolynomial (Fin d) ℂ) (n : ℕ)
    (x : Fin d → ℂ) (h : eval x p = n) : eval x (simplexBinom p n) = 1 := by
  simp only [simplexBinom, map_mul, map_prod, map_sub, eval_C, h]
  have fact : (∏ i ∈ Finset.range n, ((i : ℂ)+1)) = (n.factorial : ℂ) := by
    clear h
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        mul_comm]
  have e : (∏ k ∈ Finset.range n, ((n : ℂ) - k)) = (n.factorial : ℂ) := by
    rw [← Finset.prod_range_reflect, ← fact]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [e, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

private theorem simplexBinom_lt (p : MvPolynomial (Fin d) ℂ) (n k : ℕ)
    (x : Fin d → ℂ) (h : eval x p = k) (hk : k < n) :
    eval x (simplexBinom p n) = 0 := by
  simp only [simplexBinom, map_mul, map_prod, map_sub, eval_C, h]
  rw [Finset.prod_eq_zero (f := fun i : ℕ => (k : ℂ) - i)
    (Finset.mem_range.mpr hk) (sub_self (k : ℂ)), mul_zero]

theorem simplexBasis_eval (b a : JetIndex d J) :
    eval (fun i => (a.val i : ℂ)) (simplexBasis b) = if b = a then 1 else 0 := by
  let x := fun i => (a.val i : ℂ)
  have hx (i : Fin d) : eval x (X i) = (a.val i : ℂ) := eval_X i
  have ha : jetDegree a.val < J := a.property
  have hb : jetDegree b.val < J := b.property
  have hs : eval x (C ((J-1 : ℕ) : ℂ) - ∑ i, X i) =
      ((J-1-jetDegree a.val : ℕ) : ℂ) := by
    rw [map_sub, eval_C, map_sum, Nat.cast_sub (show jetDegree a.val ≤ J-1 by omega)]
    simp only [hx, jetDegree, Nat.cast_sum]
  change eval x (simplexBasis b) = _
  rw [simplexBasis, map_mul, map_prod]
  by_cases he : b = a
  · subst b
    rw [ite_eq_left rfl, simplexBinom_diag _ _ _ hs, mul_one]
    exact Finset.prod_eq_one fun i _ => simplexBinom_diag _ _ _ (hx i)
  rw [ite_eq_right he]
  by_cases h : ∀ i, b.val i ≤ a.val i
  · have lt : ∃ i, b.val i < a.val i := by
      by_contra! hn
      exact he (Subtype.ext (funext fun i => le_antisymm (h i) (hn i)))
    obtain ⟨i, hi⟩ := lt
    have hdeg : jetDegree b.val < jetDegree a.val :=
      Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ i, hi⟩
    rw [simplexBinom_lt _ _ _ _ hs (by omega), mul_zero]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (f := fun j => eval x (simplexBinom (X j) (b.val j)))
      (Finset.mem_univ i) (simplexBinom_lt _ _ _ _ (hx i) hi),
      zero_mul]

private theorem simplexSub_degree (p q : MvPolynomial (Fin d) ℂ)
    (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) :
    (p-q).totalDegree ≤ 1 := by
  rw [show p-q = p + C (-1 : ℂ) * q by simp [sub_eq_add_neg]]
  refine (totalDegree_add _ _).trans (max_le hp ((totalDegree_mul _ _).trans ?_))
  simpa using hq

theorem simplexBinom_degree (p : MvPolynomial (Fin d) ℂ) (n : ℕ)
    (hp : p.totalDegree ≤ 1) : (simplexBinom p n).totalDegree ≤ n := by
  unfold simplexBinom
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (1 : ℕ) :=
      Finset.sum_le_sum fun i _ => simplexSub_degree _ _ hp (by rw [totalDegree_C]; decide)
    _ = _ := by simp

theorem simplexBasis_degree (b : JetIndex d J) : (simplexBasis b).totalDegree < J := by
  have h : (∑ i : Fin d, (X i : MvPolynomial (Fin d) ℂ)).totalDegree ≤ 1 :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ _ => by simp)
  unfold simplexBasis
  refine lt_of_le_of_lt ((totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ =>
      simplexBinom_degree _ _ (by simp)))
    (simplexBinom_degree _ _ (simplexSub_degree _ _ (by rw [totalDegree_C]; decide) h)))) ?_
  change jetDegree b.val + (J-1-jetDegree b.val) < J
  have hb : jetDegree b.val < J := b.property
  omega

end
end Q484.Smooth

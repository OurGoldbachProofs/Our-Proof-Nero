import Mathlib

namespace Q484.Height

/- Lines 2066–2083. The coefficient estimate includes the cost of jet extraction.
The summability premise is supplied by convergence on the larger polydisk. -/
theorem jet_tail_bound {ι K : Type*} [NormedAddCommGroup K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (f : ι → K) (order : ι → ℕ) (cut : ℕ) (B r : ℝ)
    (hB : 0 ≤ B) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (high : ∀ i, cut < order i)
    (coeff : ∀ i, ‖f i‖ ≤ B * r ^ order i)
    (conv : Summable f) :
    ‖∑' i, f i‖ ≤ B * r ^ (cut + 1) := by
  classical
  have partial_bound (s : Finset ι) : ‖∑ i ∈ s, f i‖ ≤ B * r ^ (cut + 1) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, norm_zero]; positivity
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (ultra _ _).trans (max_le ((coeff a).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr' (high a)) hB)) ih)
  exact le_of_tendsto conv.hasSum.norm (Filter.Eventually.of_forall partial_bound)

/- Lines 2098–2106. The exponential contributes an extra factorial. -/
private theorem jet_factorial_pair (m n : ℕ) :
    m.factorial * n.factorial ∣ (m + n).factorial := by
  refine ⟨(m+n).choose n, ?_⟩
  rw [← Nat.add_choose_mul_factorial_mul_factorial m n]
  ac_rfl

theorem jet_partition_denom (orders : List ℕ) (c : ℕ) :
    (orders.map fun h => (c * h).factorial).prod ∣ (c * orders.sum).factorial := by
  induction orders with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.mul_add]
    exact dvd_trans (mul_dvd_mul (dvd_refl _) ih) (jet_factorial_pair _ _)

theorem jet_exp_denom (orders : List ℕ) (c : ℕ)
    (positive : ∀ h ∈ orders, 0 < h) :
    (orders.map fun h => (c * h).factorial).prod * orders.length.factorial ∣
      ((c + 1) * orders.sum).factorial := by
  have hl : orders.length ≤ orders.sum := by
    induction orders with
    | nil => simp
    | cons a l ih =>
      have h := positive a (by simp)
      have h' := ih (fun i hi => positive i (List.mem_cons_of_mem _ hi))
      simp only [List.length_cons, List.sum_cons]
      omega
  rw [Nat.add_mul, one_mul]
  exact dvd_trans (mul_dvd_mul (jet_partition_denom orders c)
    (Nat.factorial_dvd_factorial hl)) (jet_factorial_pair _ _)

/- Lines 2107–2120. A monomial in the truncated product has denominator
bounded by the factors below, independently of its partition. -/
theorem jet_common_denom (orders : List ℕ) (c base N cut degree jet k u v : ℕ)
    (positive : ∀ h ∈ orders, 0 < h)
    (hcut : orders.sum ≤ cut) (hk : k ≤ jet)
    (hu : u ≤ cut + degree + jet) (hv : v ≤ cut + degree + jet) :
    base ^ u * ((orders.map fun h => (c * h).factorial).prod * orders.length.factorial) *
      k.factorial * N ^ v ∣
    base ^ (cut + degree + jet) * ((c + 1) * cut).factorial *
      jet.factorial * N ^ (cut + degree + jet) := by
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow base hu)
    (dvd_trans (jet_exp_denom orders c positive)
      (Nat.factorial_dvd_factorial (Nat.mul_le_mul_left _ hcut))))
    (Nat.factorial_dvd_factorial hk)) (pow_dvd_pow N hv)

section Correction
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/- Lines 2124–2134. The first difference accounts for omitted rows and
the original right correction. -/
theorem jet_correction_rank (L Dstar D C : Matrix ι ι K) :
    (L - Dstar + D * (1 - C)).rank ≤ (L - Dstar).rank + (1 - C).rank := by
  have sumRank (A B : Matrix ι ι K) : (A + B).rank ≤ A.rank + B.rank := by
    have h : LinearMap.range (A + B).mulVecLin ≤
        LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.mem_sup.mpr
        ⟨A.mulVecLin x, ⟨x, rfl⟩, B.mulVecLin x, ⟨x, rfl⟩,
          (Matrix.add_mulVec A B x).symm⟩
    refine (Submodule.finrank_mono h).trans ?_
    exact (Nat.le_add_right _ _).trans_eq
      (Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin))
  exact (sumRank _ _).trans (Nat.add_le_add le_rfl (Matrix.rank_mul_le_right _ _))

theorem jet_correction_identity (L Dstar D C lift : Matrix ι ι K) :
    L - (D * C + lift) = Dstar - D + (L - Dstar + D * (1 - C) - lift) := by
  rw [mul_sub, mul_one]
  abel
end Correction

/- Lines 2135–2143. Entrywise bounds retain the same precision. -/
theorem jet_replacement_bound {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [NormedField K] (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (L Dstar D C lift : Matrix ι ι K) (ε : ℝ)
    (tail : ∀ i j, ‖(D - Dstar) i j‖ ≤ ε)
    (lifting : ∀ i j, ‖(L - Dstar + D * (1 - C) - lift) i j‖ ≤ ε)
    (i j : ι) : ‖(L - (D * C + lift)) i j‖ ≤ ε := by
  rw [jet_correction_identity L Dstar D C lift, Matrix.add_apply]
  refine (ultra _ _).trans (max_le ?_ (lifting i j))
  rw [← neg_sub D Dstar, Matrix.neg_apply, norm_neg]
  exact tail i j

end Q484.Height

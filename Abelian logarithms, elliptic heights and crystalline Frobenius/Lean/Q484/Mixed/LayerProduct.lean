import Mathlib

namespace Q484.Mixed
open MvPolynomial
noncomputable section

variable {V F L : Type*} [Field F] [NormedField L] [CompleteSpace L] [IsUltrametricDist L]

def layerProduct (P Q : ℕ → MvPolynomial V F) (h : ℕ) : MvPolynomial V F :=
  ∑ i ∈ Finset.range (h + 1), P i * Q (h - i)

theorem layerProduct_degree (P Q : ℕ → MvPolynomial V F) (extra : ℕ)
    (hP : ∀ i, (P i).totalDegree ≤ i + extra)
    (hQ : ∀ i, (Q i).totalDegree ≤ i) (h : ℕ) :
    (layerProduct P Q h).totalDegree ≤ h + extra := by
  unfold layerProduct
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  have := Finset.mem_range.mp hi
  refine (totalDegree_mul _ _).trans ((Nat.add_le_add (hP i) (hQ (h - i))).trans ?_)
  omega

/-- The Cauchy product preserves the geometric ratio at a receiving place.
The evaluation may include transport of coefficients to the completion. -/
theorem layerProduct_hasSum (φ : MvPolynomial V F →+* L)
    (P Q : ℕ → MvPolynomial V F) {a b : L} {A B : ℝ}
    (hp : HasSum (fun i => φ (P i)) a) (hq : HasSum (fun i => φ (Q i)) b)
    (hP : ∀ i : ℕ, ‖φ (P i)‖ ≤ A * (1 / 2 : ℝ) ^ i)
    (hQ : ∀ i : ℕ, ‖φ (Q i)‖ ≤ B * (1 / 2 : ℝ) ^ i) :
    HasSum (fun h => φ (layerProduct P Q h)) (a * b) ∧
    ∀ h : ℕ, ‖φ (layerProduct P Q h)‖ ≤ A * B * (1 / 2 : ℝ) ^ h := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hP 0)
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hQ 0)
  have geo := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have sp : Summable (fun i => ‖φ (P i)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hP (geo.mul_left A)
  have sq : Summable (fun i => ‖φ (Q i)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hQ (geo.mul_left B)
  constructor
  · have hs := hasSum_sum_range_mul_of_summable_norm
      (f := fun i => φ (P i)) (g := fun i => φ (Q i)) sp sq
    rw [hp.tsum_eq, hq.tsum_eq] at hs
    simpa only [layerProduct, map_sum, map_mul] using hs
  · intro h
    rw [layerProduct, map_sum]
    suffices ∀ s : Finset ℕ, s ⊆ Finset.range (h + 1) →
        ‖∑ i ∈ s, φ (P i * Q (h - i))‖ ≤ A * B * (1 / 2 : ℝ) ^ h from
      this _ (Finset.Subset.refl _)
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; rw [Finset.sum_empty, norm_zero]; positivity
    | @insert i s hi ih =>
      intro sub
      have his : i ≤ h := Nat.le_of_lt_succ (Finset.mem_range.mp
        (sub (Finset.mem_insert_self _ _)))
      rw [Finset.sum_insert hi]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ?_ (ih (fun j hj => sub (Finset.mem_insert_of_mem hj))))
      rw [map_mul, norm_mul]
      refine (mul_le_mul (hP i) (hQ (h - i)) (norm_nonneg _) (by positivity)).trans ?_
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le his]

end
end Q484.Mixed

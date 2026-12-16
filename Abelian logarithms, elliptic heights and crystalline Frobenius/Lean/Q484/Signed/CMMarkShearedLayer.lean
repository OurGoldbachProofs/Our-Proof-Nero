import Q484.Signed.CMMarkShearedMatrix
import Q484.Signed.CMMarkShearNorm

namespace Q484.Signed
open Polynomial

variable {K ι : Type} [NormedField K] [IsUltrametricDist K] [Fintype ι]

noncomputable def cmShearedLayer (P : ι → Polynomial K) (S : Finset (ι → ℕ))
    (a : ℕ → (ι → ℕ) → K) (h : ℕ) : Polynomial K :=
  ∑ t ∈ S, C (a h t) * ∏ i, (P i)^(t i)

theorem cm_sheared_layer_cut (P : ι → Polynomial K) (S : Finset (ι → ℕ))
    (a : ℕ → (ι → ℕ) → K) (J L : ℕ) {A B r : ℝ} {v : K}
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : ∀ t ∈ S, ∑ i, t i ≤ J) (hd : ∀ i, (P i).natDegree ≤ 2)
    (hn : ∀ i k, ‖(P i).coeff k‖ ≤ B)
    (hb : ∀ h t, t ∈ S → ‖a h t‖ ≤ A * r^h)
    (hv : HasSum (fun h => ∑ t ∈ S, a h t * ∏ i, ((P i).eval 1)^(t i)) v) :
    ‖v - cmShearedCut (fun h k => (cmShearedLayer P S a h).coeff k) J L‖ ≤
      A * B^J * r^(L+1-2*J) := by
  have hB₀ := zero_le_one.trans hB
  apply cm_sheared_polynomial_cut (cmShearedLayer P S a) J L (by positivity) hr hr'
  · intro h
    unfold cmShearedLayer
    have aux (U : Finset (ι → ℕ)) (hu : U ⊆ S) :
        (∑ t ∈ U, C (a h t) * ∏ i, (P i)^(t i)).natDegree ≤ 2*J := by
      classical
      induction U using Finset.induction_on with
      | empty => simp
      | @insert t U ht ih =>
        rw [Finset.sum_insert ht]
        apply (natDegree_add_le _ _).trans
        refine max_le ?_ (ih (fun x hx => hu (Finset.mem_insert_of_mem hx)))
        apply natDegree_mul_le.trans
        rw [natDegree_C, zero_add]
        exact (cm_shear_monomial_degree P t hd).trans
          (Nat.mul_le_mul_left 2 (hs t (hu (Finset.mem_insert_self t U))))
    exact aux S (Finset.Subset.refl S)
  · intro h k _
    rw [cmShearedLayer,finsetSum_coeff]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro t ht
    rw [coeff_C_mul, norm_mul, mul_right_comm A (B^J)]
    exact mul_le_mul (hb h t ht)
      ((cm_mark_shear_norm P t hB₀ hn k).trans (pow_le_pow_right₀ hB (hs t ht)))
      (norm_nonneg _) (by positivity)
  · simpa only [cmShearedLayer, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_pow] using hv

end Q484.Signed

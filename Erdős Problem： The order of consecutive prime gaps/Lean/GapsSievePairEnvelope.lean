import GapsSieveBounds
import GapsSievePairSupport
import GapsSievePairFold
import GapsSievePairDiagBase
import GapsSievePairSwap
open Finset
namespace Gaps.Sieve
variable {K W N : ℕ} {i j : Fin K} {d : Fin K → ℕ}

theorem pair_y_bound (hn : 1 < N) (hd : d ∈ box K W N) :
    |y N d| ≤ ∏ k, pairG K N (d k) := by
  have h : 0 ≤ ∏ k, pairG K N (d k) := prod_nonneg fun _ _ => pairG_nonneg _ _ _
  by_cases z : y N d = 0
  · rwa [z,abs_zero]
  have eq : (∏ k, pairG K N (d k)) = ∏ k, varG K (Real.log (d k) / Real.log N) :=
    prod_congr rfl fun k _ => ite_eq_left (pair_coord_bound hn hd z k)
  rw [abs_of_nonneg (y_nonneg hn hd),y,← eq]
  exact mul_le_of_le_one_left h (max_le zero_le_one (min_le_left _ _))

theorem pair_coeff_envelope (hne : i ≠ j) (hn : 1 < N) (hd : d ∈ box K W N) :
    |pairCoeff W N i j d| ≤ pairEnvelope W N i j d := by
  refine le_trans (pair_fold_bound hn
    (t := ∏ k ∈ (univ.erase i).erase j, pairG K N (d k)) ?_) ?_
  · intro u hu v hv
    rw [← prod_pair_swap hne (fun _ => pairG K N) d u v]
    exact pair_y_bound hn (pair_box_update hd hu hv)
  · rw [pairEnvelope,prod_pair_split hne (pairEntry W N i j)]
    have eo : (∏ k ∈ (univ.erase i).erase j, pairEntry W N i j k (d k)) =
        ∏ k ∈ (univ.erase i).erase j, pairG K N (d k) := by
      apply prod_congr rfl
      intro k hk
      exact ite_eq_right (not_or.mpr ⟨(mem_erase.mp (mem_erase.mp hk).2).1,(mem_erase.mp hk).1⟩)
    have ei : ∀ k, k = i ∨ k = j → pairEntry W N i j k (d k) =
        weightedMass W N (1/20) (varG K) * pairCut W N (d k) := by
      intro k hk
      simp only [pairEntry,ite_eq_left hk,pairCut,div_eq_mul_inv,mul_ite,mul_zero]
    rw [eo,ei _ (.inl rfl),ei _ (.inr rfl)]
    exact le_of_eq (by ring)

theorem pair_coeff_support (hne : i ≠ j) (hn : 1 < N) (hd : d ∈ box K W N)
    (nz : pairCoeff W N i j d ≠ 0) :
    (∏ k, (d k:ℝ)) ≤ (N:ℝ)^(9/20:ℝ) := by
  obtain ⟨hi,hj,u,hu,v,hv,hy⟩ := pair_coeff_nonzero nz
  exact pair_prod_bound hne d u v (mem_Icc.mp (mem_filter.mp hu).1).1
    (mem_Icc.mp (mem_filter.mp hv).1).1 hi hj (y_nonzero hn (pair_box_update hd hu hv) hy)
#print axioms pair_coeff_envelope
#print axioms pair_coeff_support
end Gaps.Sieve

import Q484.Smooth.Precision
import Q484.Smooth.FinalBudget

namespace Q484.Smooth

theorem combined_budget {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (L R : List (Matrix I I ℂ)) (D E target : Matrix I J ℂ)
    {U M P : ℕ} {B δ : ℝ}
    (h : List.Forall₂ (fun X Y => ∀ i j, entryApprox B δ (X i j) (Y i j)) L R)
    (he : ∀ i j, entryApprox B δ (D i j) (E i j))
    (hd : Fintype.card I ≤ 2^U) (hn : L.length ≤ U)
    (hb : 0 ≤ B) (hB : B ≤ 2^M) (hδ : δ ≤ 1 / 2^P)
    (hc : Fintype.card (I × J) ≤ 2^U)
    (hu : 4 ≤ U) (hm : U^400 ≤ M) (hp : M*U^3 ≤ P)
    (ht : (∑ p : I × J, ‖(R.prod * E) p.1 p.2 - target p.1 p.2‖) ≤
      1 / (2 : ℝ)^(U^400 + 1)) :
    (∑ p : I × J, ‖(L.prod * D) p.1 p.2 - target p.1 p.2‖) ≤
      1 / (2 : ℝ)^(U^400) := by
  have hr := (roundedChain_global L R D E h he hd hn hb hB hδ hc).trans
    (precision_budget hu hm hp)
  calc
    _ ≤ ∑ p : I × J, (‖(L.prod * D) p.1 p.2 - (R.prod * E) p.1 p.2‖ +
        ‖(R.prod * E) p.1 p.2 - target p.1 p.2‖) :=
      Finset.sum_le_sum fun _ _ => norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      refine (add_le_add hr ht).trans_eq ?_
      rw [pow_succ]
      ring

end Q484.Smooth

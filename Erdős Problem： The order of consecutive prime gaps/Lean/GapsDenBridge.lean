import GapsDenMain
open Finset Filter
open scoped Classical
namespace Gaps.Density
theorem Estimates.events {K m : ℕ} (est : Estimates m K) (hm : 400*3 ≤ m) (hK : 0 < K) :
    EventEstimates K := by
  obtain ⟨a,C,D,ha,hC,hD,est⟩ := est
  refine ⟨a*((11/50:ℝ)*m/K),C,D,by have : 0 < m := (by omega); positivity,hC,hD,?_⟩
  filter_upwards [est,eventually_gt_atTop 1] with N h hN
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  intro y hy yl
  obtain ⟨A,w,pos,mean,prob,overlap,extra⟩ := h y hy yl
  refine ⟨A,w,pos,mean,?_,?_,overlap,extra⟩
  · intro H el n hn
    obtain ⟨h,m,eq,_⟩ := el.2
    obtain ⟨b,hb,μ,mom,hw⟩ := prob H el h m eq
    rw [hw n hn]
    exact mul_nonneg (le_trans (by positivity) hb) (mom.nonneg n)
  · intro H el h mono eq parts sz part
    obtain ⟨b,hb,μ,mom,hw⟩ := prob H el h mono eq
    calc
      _ = a*N / Real.log N ^ K * ((11/50 : ℝ)*m/K) := by ring
      _ ≤ _ := by
        refine (mul_le_mul hb (mom.blocks (k:=3) (by decide) hm hK parts sz part)
          (by positivity) (le_trans (by positivity) hb)).trans ?_
        rw [mul_sum]
        apply le_of_eq
        apply sum_congr rfl
        intro n hn
        rw [hw n hn]
        split <;> simp
#print axioms Estimates.events
end Gaps.Density

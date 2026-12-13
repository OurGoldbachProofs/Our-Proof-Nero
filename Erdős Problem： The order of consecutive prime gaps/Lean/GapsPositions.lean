import GapsExact
open Finset Filter
namespace Gaps.Fac

/-- Read the recurrence of gaps as infinitely many translates of one
fixed tuple of positions, with no extra prime between the ends. -/
theorem select_positions {k K M L : ℕ} {H : Fin K → ℕ}
    (hk : 0 < k) (hm : k ≤ M) (hK : K = M*2^L)
    (mom : FixedMoments k K) (mono : StrictMono H) (adm : Admissible H) :
    ∃ I : Fin (k+1) → Fin K, StrictMono I ∧
      (∑ i : Fin k, pairCost L (I i.castSucc) (I i.succ)) ≤ 512*k ∧
      {n : ℕ | (∀ j, Nat.Prime (n + H (I j))) ∧
        ∀ i : Fin k, ∀ t : ℕ, n + H (I i.castSucc) < t →
          t < n + H (I i.succ) → ¬ Nat.Prime t}.Infinite := by
  obtain ⟨I,inc,sum,recurs⟩ := select_run hk hm hK mom mono adm
  refine ⟨I,inc,sum,Set.infinite_iff_exists_gt.mpr ?_⟩
  intro B
  obtain ⟨p,large,P,start,sinc,prime,step,adj⟩ := recurs (B+1+H (I 0))
  let n := p - H (I 0)
  have eq : ∀ i, P i = n + H (I i) := by
    intro i
    induction i using Fin.induction with
    | zero => unfold n; omega
    | succ j ih =>
      have a := sinc (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
      have b := mono (inc (show j.castSucc < j.succ from Fin.castSucc_lt_succ))
      have c : P j.succ - P j.castSucc = H (I j.succ) - H (I j.castSucc) := step j
      omega
  refine ⟨n,⟨fun i => eq i ▸ prime i,?_⟩,by unfold n; omega⟩
  intro i t lo hi
  exact adj i t (by rw [eq]; exact lo) (by rw [eq]; exact hi)
#print axioms select_positions
end Gaps.Fac

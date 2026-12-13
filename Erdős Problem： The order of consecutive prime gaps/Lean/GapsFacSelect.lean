import GapsSteps
import GapsBlocksCost
import GapsFacLevels
import GapsFacRun
open Finset Filter

namespace Gaps.Fac
theorem select_run {k K M L : ℕ} {H : Fin K → ℕ}
    (hk : 0 < k) (hm : k ≤ M) (hK : K = M*2^L)
    (mom : FixedMoments k K) (mono : StrictMono H) (adm : Admissible H) :
    ∃ I : Fin (k+1) → Fin K, StrictMono I ∧
      (∑ i : Fin k, pairCost L (I i.castSucc) (I i.succ)) ≤ 512*k ∧
      Recurs (fun j : Fin k => H (I j.succ) - H (I j.castSucc)) := by
  have pos : 0 < K := hK.symm ▸ Nat.mul_pos (hk.trans_le hm) (by positivity)
  obtain ⟨S,bound,recS⟩ := fixed_to_recurs (P := fun S =>
    (∑ i ∈ S, ∑ j ∈ S, if i < j then pairCost L i j else 0) + 1024*k ≤ 512*S.card)
    mono (by
      filter_upwards [mom H mono adm] with N h
      obtain ⟨w,hw,clean⟩ := h
      obtain ⟨n,hn,hnw,hb⟩ := hw.run hk hm pos (pairCost L) (pairCost_le_sum hK)
      exact ⟨n,hn,clean n hn hnw,by omega⟩)
  obtain ⟨I,inc,sel,step,low⟩ := run_small S (pairCost L) hk bound
  refine ⟨I,inc,low,?_⟩
  intro B
  obtain ⟨n,hn,clean,eq⟩ := recS B
  subst S
  exact ⟨_,hn.trans (Nat.le_add_right _ _),realizes_of_step mono clean inc sel step⟩
#print axioms select_run
end Gaps.Fac

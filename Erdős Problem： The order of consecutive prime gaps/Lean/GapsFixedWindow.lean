import GapsFixedCompare
import GapsFixedSelect
import GapsFixedPartition
import GapsFixedRank
import GapsFixedOrient
import GapsFixedSep
import GapsBlocks
namespace Gaps.Fixed

theorem window {K k B : ℕ} {R : ℝ} (hR : 1 < R)
    {rev dec : Bool} {U H e : Fin K → ℕ} (dom : Dominates R e U)
    (mir : Mirror rev U H) (lay : Layout B dec e) {S : Finset (Fin K)}
    (two : Gaps.TwoBlocks k (blocks B rev) S) (p : Fin k) :
    ∃ (I : Fin (k+1) → Fin K) (π : Equiv.Perm (Fin k)),
      StrictMono I ∧ (∀ i, I i ∈ S) ∧
      (∀ i : Fin k, ∀ x ∈ S, I i.castSucc < x → x < I i.succ → False) ∧
      HasOrder (fun i : Fin k => H (I i.succ) - H (I i.castSucc)) π ∧
      Separated R (fun i : Fin k => H (I i.succ) - H (I i.castSucc)) ∧
      Pattern rev dec p π := by
  obtain ⟨a,c,lt,ha,hc⟩ := two
  rw [blocks_card] at ha hc
  obtain ⟨f,inc,mem,step,early,late⟩ :=
    select_window (fromSet rev S) (fun i => i.val / B)
      (fun _ _ h => Nat.div_le_div_right (Fin.le_def.mp h)) (Fin.lt_def.mp lt) ha hc p
  obtain ⟨I,hi,hm,hs,eq⟩ := orient_window mir inc mem step
  have hsep := sep_orient (d' := fun i : Fin k => H (I i.succ) - H (I i.castSucc)) rev eq (sep dom lay.inj inc)
  obtain ⟨π,ord⟩ := rank_of_sep hR hsep
  exact ⟨I,π,hi,hm,hs,ord,hsep,pattern_of_window hR dom lay inc p early late ord eq⟩
#print axioms window
end Gaps.Fixed

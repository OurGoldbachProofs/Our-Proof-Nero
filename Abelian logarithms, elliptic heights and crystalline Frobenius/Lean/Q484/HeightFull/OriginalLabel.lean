import Q484.HeightFull.LabelSplit

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping Q484.Upper
variable {I : Type} [LinearOrder I] {p : ℕ} [Fact p.Prime]
noncomputable section

def originalLabels (I : Type) [LinearOrder I] (n : ZMod p) (hn : n ≠ 0) :
    (Col I (PairIndex I) → ZMod p) ≃ MOneCoords I (ZMod p) × PureCopies (ZMod p) where
  toFun x := splitPureCopies I (ZMod p) (unscaleMark n x)
  invFun z := markRescale n ((splitPureCopies I (ZMod p)).symm z)
  left_inv x := by simp only [Equiv.symm_apply_apply,rescale_unscale n hn]
  right_inv z := by
    have cancel (x : Col I (PairIndex I) → ZMod p) : unscaleMark n (markRescale n x) = x := by
      funext a
      cases a <;> simp [unscaleMark,markRescale] <;> field_simp
    simp only [cancel,Equiv.apply_symm_apply]

theorem original_labels_action [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] (e n : ZMod p) (hn : n ≠ 0)
    (u : I → ZMod p × ZMod p) (c : PairIndex I → ZMod p)
    (T : (Col I (PairIndex I) → ZMod p) → (Col I (PairIndex I) → ZMod p))
    (act : ∀ m Y, columnSplit I p (T ((columnSplit I p).symm (m,Y))) =
      (mOneAct e 1 u (fun a => c a / n) m,Y))
    (m : MOneCoords I (ZMod p)) (Y : PureCopies (ZMod p)) :
    originalLabels I n hn (T ((originalLabels I n hn).symm (m,Y))) =
      (mOneAct e n u c m,Y) := by
  have ht (x : Col I (PairIndex I) → ZMod p) :
      T x = markFieldAct (fun a : PairIndex I => a.val.1) (fun a => a.val.2) e n u c x := by
    apply (columnSplit I p).injective
    rw [label_split]
    simpa only [Prod.mk.eta,LinearEquiv.symm_apply_apply] using
      act (columnSplit I p x).1 (columnSplit I p x).2
  have hs (x : Col I (PairIndex I) → ZMod p) :
      originalLabels I n hn (T x) =
        (mOneAct e n u c (originalLabels I n hn x).1,(originalLabels I n hn x).2) := by
    rw [ht]
    exact label_scaled e n hn u c x
  rw [hs,Equiv.apply_symm_apply]

end
end Q484.Height

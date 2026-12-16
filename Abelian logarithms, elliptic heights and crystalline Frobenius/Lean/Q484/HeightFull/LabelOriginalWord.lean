import Q484.HeightFull.OriginalLabel

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping Q484.Upper
variable {I G : Type} [Group G] [LinearOrder I]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  {N p : ℕ} [Fact p.Prime]

theorem original_label_word_image (h : p ∣ N) (σ : G →* CoordinateAut (Col I (PairIndex I)) N)
    (e n : ZMod p) (hn : n ≠ 0)
    (act : ∀ (u : I → ZMod p × ZMod p) (c : PairIndex I → ZMod p), ∃ g : G,
      ∀ m Y, originalLabels I n hn (reduceRepresentation h σ g ((originalLabels I n hn).symm (m,Y))) =
        (mOneAct e n u c m,Y))
    (u : I → ZMod p × ZMod p) (c : PairIndex I → ZMod p) :
    ∃ g : G, ∀ k x, reduceRepresentation h (wordRepresentation k σ) g x =
      (Matrix.of fun i j : MarkWord I (PairIndex I) k => ∏ s,
        markFieldMatrix (fun a : PairIndex I => a.val.1) (fun a => a.val.2) e n u c
          (i s) (j s)).mulVec x := by
  obtain ⟨g,hg⟩ := act u c
  have hs (x : Col I (PairIndex I) → ZMod p) :
      reduceRepresentation h σ g x =
        markFieldAct (fun a : PairIndex I => a.val.1) (fun a => a.val.2) e n u c x := by
    apply (originalLabels I n hn).injective

    have he := hg (originalLabels I n hn x).1 (originalLabels I n hn x).2
    rw [Prod.mk.eta,Equiv.symm_apply_apply] at he
    exact he.trans (label_scaled e n hn u c x).symm
  have hm : LinearMap.toMatrix' (reduceRepresentation h σ g).toLinearMap =
      markFieldMatrix (fun a : PairIndex I => a.val.1) (fun a => a.val.2) e n u c := by
    ext i j
    rw [LinearMap.toMatrix'_apply,markFieldMatrix,LinearMap.toMatrix'_apply]
    exact congrFun (hs (Pi.single j 1)) i
  exact ⟨g, fun k x => by rw [wordRepresentation_reduce,hm]⟩

end Q484.Height


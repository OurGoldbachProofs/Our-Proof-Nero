import Q484.Height.WordMatrix
import Q484.Height.WordReduction

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Upper Q484.Stopping

variable {I Γ G : Type} [Group G] [Group Γ] [LinearOrder I] [Fintype I]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  {N p : ℕ} [Fact p.Prime]

/-- Restrict the same automorphism before taking any tensor factors. -/
theorem word_image (d : ℕ) (h : p ∣ N)
    (σ : G →* CoordinateAut (Col I (PairIndex I)) N)
    (e n : ZMod p) (hn : n ≠ 0)
    (ρ : Γ →* Equiv.Perm (MOneCoords I (ZMod p)))
    (lifts : ∀ (u : I → ZMod p × ZMod p) (c : PairIndex I → ZMod p), ∃ γ : Γ,
      ∀ y, withPureCopies ρ γ y = heisenberg e n u c y)
    (restrict : Γ → G)
    (compatible : ∀ γ x, reduceRepresentation h σ (restrict γ) x =
      markRescale n (withPureCopies ρ γ (unscaleMark n x)))
    (u : I → ZMod p × ZMod p) (c : PairIndex I → ZMod p) :
    ∃ g : G, ∀ x, reduceRepresentation h (wordRepresentation d σ) g x =
      (Matrix.of fun i j : MarkWord I (PairIndex I) d =>
        ∏ t, markFieldMatrix (fun a : PairIndex I => a.val.1) (fun a => a.val.2)
          e n u c (i t) (j t)).mulVec x := by
  obtain ⟨γ,hγ⟩ := lifts u c
  have mat : LinearMap.toMatrix' (reduceRepresentation h σ (restrict γ)).toLinearMap =
      transportedMarkMatrix n ρ γ := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    exact congrFun (compatible γ (Pi.single j 1)) i
  refine ⟨restrict γ,fun x => ?_⟩
  rw [wordRepresentation_reduce,mat,word_matrix_eq e n hn ρ γ u c hγ]

end Q484.Height

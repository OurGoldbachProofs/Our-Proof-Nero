import Q484.Height.Heisenberg

namespace Q484.Height
open Q484.Crystal Matrix
variable {I J G K : Type} [Field K]

theorem rescale_surjective (n : K) (hn : n ≠ 0) :
    Function.Surjective (markRescale n : (Col I J → K) → (Col I J → K)) := by
  intro x
  refine ⟨fun a => match a with
    | .log i t => -n * x (.log i t)
    | .center j => -n * x (.center j)
    | a => x a, ?_⟩
  funext a
  cases a <;> simp [markRescale] <;> field_simp <;> ring

variable [LinearOrder I] [Fintype I] [Group G]
variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]

theorem kummer_tensor_image (e n : K) (he : e ≠ 0) (hn : n ≠ 0) (ht : (2:K) ≠ 0)
    (ρ : G →* Equiv.Perm (Col I (PairIndex I) → K))
    (lifts : ∀ u : I → K × K, ∃ (g : G) (c : PairIndex I → K),
      ∀ x, ρ g x = heisenberg e n u c x)
    (B : G → Matrix (Col I (PairIndex I)) (Col I (PairIndex I)) K)
    (conjugate : ∀ g w, B g *ᵥ markRescale n w = markRescale n (ρ g w))
    (k : ℕ) (τ : G → (MarkWord I (PairIndex I) k → K) → (MarkWord I (PairIndex I) k → K))
    (tensor : ∀ g x, τ g x = (Matrix.of (fun i j : MarkWord I (PairIndex I) k =>
      ∏ t, B g (i t) (j t))).mulVec x) :
    ∀ (u : I → K × K) (c : PairIndex I → K), ∃ g : G, ∀ x,
      τ g x = (Matrix.of (fun i j : MarkWord I (PairIndex I) k =>
        ∏ t, markFieldMatrix (fun p : PairIndex I => p.val.1) (fun p => p.val.2)
          e n u c (i t) (j t))).mulVec x := by
  intro u c
  obtain ⟨g,hg⟩ := heisenberg_full e n he hn ht ρ lifts u c
  have eq : B g = markFieldMatrix (fun p : PairIndex I => p.val.1) (fun p => p.val.2)
      e n u c := by
    have act (x : Col I (PairIndex I) → K) : B g *ᵥ x =
        markFieldMatrix (fun p : PairIndex I => p.val.1) (fun p => p.val.2) e n u c *ᵥ x := by
      obtain ⟨y,rfl⟩ := rescale_surjective n hn x
      rw [conjugate,hg,heisenberg,mark_rescale_action _ _ e n hn,markFieldMatrix_mulVec]
    ext i j
    have ha := act (Pi.single j 1)
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at ha
    exact congrFun ha i
  refine ⟨g,fun x => ?_⟩
  rw [tensor,eq]

end Q484.Height

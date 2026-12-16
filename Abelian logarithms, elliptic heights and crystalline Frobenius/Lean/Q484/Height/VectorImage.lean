import Q484.Height.MarkedBasis

namespace Q484.Height
open Q484.Crystal Matrix

variable {E A V Γ G I K : Type} [AddCommGroup E] [AddCommGroup A] [AddCommGroup V]
  [Group Γ] [DistribMulAction Γ E] [DistribMulAction Γ A] [Group G]
  [LinearOrder I] [Field K] [Fintype I]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]

/-- Lift the simultaneous Kummer translations from the marked quotient.
The absolute group over the pure torsion field maps into the finite test group by restriction. -/
theorem vector_tensor_image (N : ℕ) (P : E) (fixed : ∀ g : Γ, g • P = P)
    (i : V →+ E) (p : E →+ A) (hi : Function.Injective i)
    (hp : Function.Surjective p) (hex : ∀ z, p z = 0 ↔ ∃ v, i v = z)
    (hN : Function.Bijective (fun v : V => N • v)) (comm : ∀ (g : Γ) y, p (g • y) = g • p y)
    (b : MarkedDivision N (p P) ≃ MOneCoords I K)
    (e n : K) (he : e ≠ 0) (hn : n ≠ 0) (ht : (2:K) ≠ 0)
    (lifts : ∀ u : I → K × K, ∃ (γ : Γ) (c : PairIndex I → K),
      ∀ y, b (markedTranslate N (p P) (fun a => (comm a P).symm.trans
        (congrArg p (fixed a))) γ y) = mOneAct e n u c (b y))
    (restrict : Γ → G)
    (k : ℕ) (τ : G → (MarkWord I (PairIndex I) k → K) → (MarkWord I (PairIndex I) k → K))
    (action : ∀ g : Γ, ∀ x, τ (restrict g) x =
      (Matrix.of (fun a d : MarkWord I (PairIndex I) k =>
        ∏ t, transportedMarkMatrix n (markedInBasis N P fixed
          ((vectorMarkedEquiv N i p hi hp hex hN P).trans b)) g (a t) (d t))).mulVec x) :
    ∀ (u : I → K × K) (c : PairIndex I → K), ∃ g : G, ∀ x,
      τ g x = (Matrix.of (fun a d : MarkWord I (PairIndex I) k =>
        ∏ t, markFieldMatrix (fun p : PairIndex I => p.val.1) (fun p => p.val.2)
          e n u c (a t) (d t))).mulVec x := by
  refine mOne_tensor_image e n he hn ht (markedInBasis N P fixed
    ((vectorMarkedEquiv N i p hi hp hex hN P).trans b)) ?_ k τ ?_
  · rw [markedInBasis_vector N P fixed i p hi hp hex hN comm b]
    intro u
    obtain ⟨γ,c,hγ⟩ := lifts u
    refine ⟨γ,c,fun x => ?_⟩
    have h := hγ (b.symm x)
    rw [b.apply_symm_apply] at h
    exact h
  · intro γ
    exact ⟨restrict γ,action γ⟩


end Q484.Height


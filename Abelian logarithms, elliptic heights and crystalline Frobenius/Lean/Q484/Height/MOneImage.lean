import Q484.Height.PureCopies
import Q484.Height.KummerImage

namespace Q484.Height
open Q484.Crystal Matrix
noncomputable section
variable {I J Γ G K : Type} [Field K]

def unscaleMark (n : K) (x : Col I J → K) : Col I J → K
  | .log i t => -n * x (.log i t)
  | .center j => -n * x (.center j)
  | a => x a

theorem rescale_unscale (n : K) (hn : n ≠ 0) (x : Col I J → K) :
    markRescale n (unscaleMark n x) = x := by
  funext a
  cases a <;> simp [unscaleMark,markRescale] <;> field_simp

variable [Group Γ] [LinearOrder I] [Fintype I]
variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]

def transportedMarkMatrix (n : K) (ρ : Γ →* Equiv.Perm (MOneCoords I K)) (γ : Γ) :
    Matrix (Col I (PairIndex I)) (Col I (PairIndex I)) K :=
  Matrix.of fun i j => markRescale n
    (withPureCopies ρ γ (unscaleMark n (Pi.single j 1))) i

/-- The small Galois group may be a quotient of a subgroup of the group
used in the prime pool. Only occurrence of its transported matrices is used.
The input on M₁ is the simultaneous lift part of Fan–Wan, Lemma 6.1. -/
theorem mOne_tensor_image (e n : K) (he : e ≠ 0) (hn : n ≠ 0) (ht : (2:K) ≠ 0)
    (ρ : Γ →* Equiv.Perm (MOneCoords I K))
    (lifts : ∀ u : I → K × K, ∃ (γ : Γ) (c : PairIndex I → K),
      ∀ x, ρ γ x = mOneAct e n u c x)
    (k : ℕ) (τ : G → (MarkWord I (PairIndex I) k → K) → (MarkWord I (PairIndex I) k → K))
    (restriction : ∀ γ : Γ, ∃ g : G, ∀ x, τ g x =
      (Matrix.of (fun i j : MarkWord I (PairIndex I) k =>
        ∏ t, transportedMarkMatrix n ρ γ (i t) (j t))).mulVec x) :
    ∀ (u : I → K × K) (c : PairIndex I → K), ∃ g : G, ∀ x,
      τ g x = (Matrix.of (fun i j : MarkWord I (PairIndex I) k =>
        ∏ t, markFieldMatrix (fun p : PairIndex I => p.val.1) (fun p => p.val.2)
          e n u c (i t) (j t))).mulVec x := by
  intro u c
  obtain ⟨γ,hγ⟩ := heisenberg_full e n he hn ht (withPureCopies ρ)
    (pureCopies_lifts e n ρ lifts) u c
  obtain ⟨g,hg⟩ := restriction γ
  have eq : transportedMarkMatrix n ρ γ =
      markFieldMatrix (fun p : PairIndex I => p.val.1) (fun p => p.val.2) e n u c := by
    ext i j
    rw [transportedMarkMatrix,Matrix.of_apply,hγ,heisenberg,
      mark_rescale_action _ _ e n hn,rescale_unscale n hn,← markFieldMatrix_mulVec,
      Matrix.mulVec_single_one]
    rfl
  refine ⟨g,fun x => ?_⟩
  rw [hg,eq]

end
end Q484.Height

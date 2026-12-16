import Q484.JointCrystal.StoppedComparison
import Q484.JointCrystal.ReductionImage

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping
variable [Fintype (Col Empty Empty)] [DecidableEq (Col Empty Empty)]

theorem empty_stable {k : ℕ} (W : Submodule ℂ (FrameTensor Empty Empty k)) :
    marksStable Empty.elim Empty.elim 1 W := by
  intro u c v hv
  have h : markMatrix (ι := Empty) (κ := Empty) Empty.elim Empty.elim 1 u c = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [markMatrix, jetMatrix, LinearMap.toMatrix'_mulVec, Matrix.one_mulVec]
    funext a
    cases a with
    | log j _ => cases j
    | center j => cases j
    | _ => simp [jetMap]
  rw [h]
  suffices tensorOp k (1 : Matrix (Col Empty Empty) (Col Empty Empty) ℂ) v = v by
    rwa [this]
  funext i
  unfold tensorOp
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    obtain ⟨t,ht⟩ := Function.ne_iff.mp (Ne.symm hji)
    apply mul_eq_zero_of_left
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    simp [Matrix.one_apply, ht]
  · simp

def pureReduction (k : ℕ) (E : Set (FrameWord Empty Empty k → ℤ)) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, ∀ [Fact p.Prime], ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p), A.det = 1 →
    ∀ x ∈ equationSpace (ZMod p) E, modTensor p (pureColMatrix A) x ∈ equationSpace (ZMod p) E

theorem physical_unmarked {K : Type} [Field K] [CharZero K]
    (B : Matrix (Fin 2) (Fin 2) K) (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (he : U.det = V.det) (hu : U.det ≠ 0)
    (cmp : StoppedComparison pureReduction 0 B U (unmarkedColumns V U)) :
    PhysicalByDegree (0 : MarkIndex Empty Empty → K) B U := by
  refine physical_of_stopped pureReduction Empty.elim Empty.elim 1 0 B U V _
    he hu (fun _ _ => rfl) ?_ cmp
  intro k
  refine ⟨0,0,?_⟩
  intro E S l hf hp hc hact
  refine ⟨empty_stable _,?_⟩
  intro p h inst a
  exact ⟨pureColMatrix (fiveShears (fun t => (a t : ZMod p))),
    hact p h _ (fiveShears_det _),fun _ _ _ => rfl⟩

end Q484.JointCrystal

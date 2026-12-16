import Q484.JointCrystal.ReductionLift
import Q484.Height.MarkedFull

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Matrix

variable {I : Type} [LinearOrder I] [Fintype I]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  {k p : ℕ} [Fact p.Prime] {F : Set (FrameWord I (PairIndex I) k → ℤ)} {e : ℤ}

/-- Both actions use the same reduction and the same invariant equations. -/
structure GroupAt (F : Set (FrameWord I (PairIndex I) k → ℤ)) (p : ℕ)
    [Fact p.Prime] (e : ℤ) where
  G : Type
  H : Type
  [groupG : Group G]
  [groupH : Group H]
  B : G → Matrix (Col I (PairIndex I)) (Col I (PairIndex I)) (ZMod p)
  mul : ∀ g h, B (g * h) = B g * B h
  stable : ∀ g, ∀ x ∈ equationSpace (ZMod p) F,
    modTensor p (B g) x ∈ equationSpace (ZMod p) F
  lift : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p), A.det = 1 →
    ∃ g m c, B g = jetMatrix A m c
  n : ZMod p
  he : (e : ZMod p) ≠ 0
  hn : n ≠ 0
  ht : (2 : ZMod p) ≠ 0
  f : H → G
  ρ : H →* Equiv.Perm (Col I (PairIndex I) → ZMod p)
  lifts : ∀ u : I → ZMod p × ZMod p, ∃ (h : H) (c : PairIndex I → ZMod p),
    ∀ x, ρ h x = heisenberg (e : ZMod p) n u c x
  conjugate : ∀ h w, B (f h) *ᵥ markRescale n w = markRescale n (ρ h w)

theorem GroupAt.pure (D : GroupAt F p e) (b : Fin 5 → ℤ) : pureLift F p b := by
  letI := D.groupG
  letI := D.groupH
  exact pureLift_of_heisenberg F D.B D.mul D.stable D.lift (e : ZMod p) D.n
    D.he D.hn D.ht D.f D.ρ D.lifts D.conjugate b

theorem GroupAt.mark (D : GroupAt F p e) (u : I → ZMod p × ZMod p)
    (c : PairIndex I → ZMod p) (x : FrameWord I (PairIndex I) k → ZMod p)
    (hx : x ∈ equationSpace (ZMod p) F) :
    modTensor p (markFieldMatrix (fun a : PairIndex I => a.val.1) (fun a => a.val.2)
      (e : ZMod p) 1 u c) x ∈ equationSpace (ZMod p) F := by
  letI := D.groupG
  letI := D.groupH
  obtain ⟨h,hh⟩ := kummer_tensor_image (e : ZMod p) D.n D.he D.hn D.ht
    D.ρ D.lifts (fun g => D.B (D.f g)) D.conjugate k
    (fun g => modTensor p (D.B (D.f g))) (fun _ _ => rfl) u (fun j => c j * D.n)
  have eq : markFieldMatrix (fun a : PairIndex I => a.val.1) (fun a => a.val.2)
      (e : ZMod p) D.n u (fun j => c j * D.n) =
      markFieldMatrix (fun a : PairIndex I => a.val.1) (fun a => a.val.2)
      (e : ZMod p) 1 u c := by
    apply Matrix.ext_of_mulVec_single
    intro a
    rw [markFieldMatrix_mulVec, markFieldMatrix_mulVec]
    funext j
    cases j <;> simp [markFieldAct, ← mul_assoc, D.hn]
  have hstable := D.stable (D.f h) x hx
  have hact := hh x
  rw [eq] at hact
  rw [hact] at hstable
  exact hstable

theorem groupAt_of_marked_full {G H E : Type} [Group G] [Group H]
    [AddCommGroup E] [DistribMulAction H E]
    (B : G → Matrix (Col I (PairIndex I)) (Col I (PairIndex I)) (ZMod p))
    (mul : ∀ g h, B (g * h) = B g * B h)
    (stable : ∀ g, ∀ x ∈ equationSpace (ZMod p) F,
      modTensor p (B g) x ∈ equationSpace (ZMod p) F)
    (lift : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p), A.det = 1 →
      ∃ g m c, B g = jetMatrix A m c)
    (n : ℤ) (he : (e : ZMod p) ≠ 0) (hn : (n : ZMod p) ≠ 0) (ht : (2 : ZMod p) ≠ 0)
    (R Q : E) (hQ : p • Q = R) (fixed : ∀ g : H, g • R = R)
    (b : killedBy p E ≃+ TorsionCoords I p)
    (kummer : Function.Surjective (fun g : H => (b (divisionCocycle p R Q hQ fixed g)).1))
    (duality : ∀ (g : H) (z : killedBy p E) (j : PairIndex I)
      (x : ZMod p) (w : ZMod p × ZMod p),
      characterPair (e : ZMod p) j (b (torsionTranslate p g z)) x
        (w + x • (b (divisionCocycle p R Q hQ fixed g)).1 j.val.2) =
          characterPair (e : ZMod p) j (b z) x w)
    (f : H → G)
    (conjugate : ∀ (hq : p • (n • Q) = n • R) (base : ∀ g : H, g • (n • R) = n • R),
      ∀ h w, B (f h) *ᵥ markRescale (n : ZMod p) w = markRescale (n : ZMod p)
        (withPureCopies (markedInBasis p (n • R) base
          (mOneBasis p (n • R) (n • Q) hq b)) h w)) :
    Nonempty (GroupAt F p e) := by
  obtain ⟨hq,base,full⟩ := marked_full_image p R Q hQ fixed b (e : ZMod p) he n hn ht kummer duality
  refine ⟨{
    G := G
    H := H
    B := B
    mul := mul
    stable := stable
    lift := lift
    n := n
    he := he
    hn := hn
    ht := ht
    f := f
    ρ := withPureCopies (markedInBasis p (n • R) base (mOneBasis p (n • R) (n • Q) hq b))
    lifts := ?_
    conjugate := conjugate hq base }⟩
  intro u
  obtain ⟨h,hh⟩ := full u 0
  exact ⟨h,0,hh⟩

end Q484.JointCrystal

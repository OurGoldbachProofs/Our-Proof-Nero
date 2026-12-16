import Q484.JointCrystal.Modular
import Q484.JointCrystal.ReductionImage
import Q484.JointCrystal.ReductionKummer

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Matrix

theorem pureLift_of_heisenberg {I G H : Type} [LinearOrder I] [Fintype I]
    [Group G] [Group H] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {k p : ℕ} [Fact p.Prime] (F : Set (FrameWord I (PairIndex I) k → ℤ))
    (B : G → Matrix (Col I (PairIndex I)) (Col I (PairIndex I)) (ZMod p))
    (mul : ∀ g h, B (g * h) = B g * B h)
    (stable : ∀ g, ∀ x ∈ equationSpace (ZMod p) F,
      modTensor p (B g) x ∈ equationSpace (ZMod p) F)
    (lift : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p), A.det = 1 →
      ∃ g m c, B g = jetMatrix A m c)
    (e n : ZMod p) (he : e ≠ 0) (hn : n ≠ 0) (ht : (2 : ZMod p) ≠ 0)
    (f : H → G) (ρ : H →* Equiv.Perm (Col I (PairIndex I) → ZMod p))
    (lifts : ∀ u : I → ZMod p × ZMod p, ∃ (h : H) (c : PairIndex I → ZMod p),
      ∀ x, ρ h x = heisenberg e n u c x)
    (conjugate : ∀ h w, B (f h) *ᵥ markRescale n w = markRescale n (ρ h w))
    (b : Fin 5 → ℤ) : pureLift F p b := by
  have translate (m : MarkIndex I (PairIndex I) → ZMod p) :
      ∃ g d, B g = jetMatrix 1 m d := by
    obtain ⟨h, d, hd⟩ := translate_of_heisenberg e n he hn ht ρ lifts
      (fun h => B (f h)) conjugate m
    exact ⟨f h, d, hd⟩
  obtain ⟨g, hg⟩ := image_agree B mul lift translate (fun i => (b i : ZMod p))
  exact ⟨B g, stable g, hg⟩

end Q484.JointCrystal

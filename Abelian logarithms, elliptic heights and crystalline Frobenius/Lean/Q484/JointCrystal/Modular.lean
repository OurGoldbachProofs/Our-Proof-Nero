import Q484.JointCrystal.ReductionPure
import Q484.JointCrystal.PureSystem
import Q484.JointCrystal.PrimeLoss
import Q484.JointCrystal.Contraction

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping
noncomputable section
variable {ι κ H : Type} [Fintype (Col ι κ)] {k : ℕ}
  [NormedAddCommGroup H] [NormedSpace ℂ H]

def pureLift (F : Set (FrameWord ι κ k → ℤ)) (p : ℕ) [Fact p.Prime]
    (b : Fin 5 → ℤ) : Prop :=
  ∃ g : Matrix (Col ι κ) (Col ι κ) (ZMod p),
    (∀ x ∈ equationSpace (ZMod p) F, modTensor p g x ∈ equationSpace (ZMod p) F) ∧
    ∀ i j, pureColumn j → g i j = shearColMatrix (fun r => (b r : ZMod p)) i j

set_option maxHeartbeats 600000 in
theorem modular_of_minor (F : Set (FrameWord ι κ k → ℤ))
    (P : FrameTensor ι κ k →L[ℂ] H)
    (hP : LinearMap.ker P.toLinearMap = pureSpace ℂ ι κ k)
    (s : Finset (Fin 5 → ℤ)) (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (lift : ∀ p ∈ S, ∀ [Fact p.Prime], ∀ b ∈ s, pureLift F p b)
    (z : ℤ) (hz : z ≠ 0) (v : FrameWord ι κ k → FrameWord ι κ k → ℤ)
    (h : ∀ (K : Type) [Field K], (z : K) ≠ 0 → ∀ y : FrameWord ι κ k → K,
        y ∈ Submodule.span K (Set.range (fun j i => (v j i : K))) ↔
          ∀ l, ∑ i, (pureSystem F l i : K) * y i = 0)
    (A B C D r : ℕ) (ha : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ 2^A)
    (hv : ∀ j i, (v j i).natAbs ≤ 2^B)
    (ht : ∀ b ∈ s, ∀ i l : FrameWord ι κ k, |shearTensorInt b i l| ≤ (2 : ℤ)^C)
    (hd : Fintype.card (FrameWord ι κ k) ≤ 2^r)
    (hm : z.natAbs ≤ 2^D) (hs : D + (2*r+A+B+C) < S.card) :
    Nonempty (ManyTests (equationSpace ℂ F) P s) := by
  have eq (K : Type) [Field K] (hK : (z : K) ≠ 0) :
      equationSpace K F ⊓ pureSpace K ι κ k =
        Submodule.span K (Set.range (fun j i => (v j i : K))) := by
    ext y
    exact (pureSystem_eq K F y).trans (h K hK y).symm
  obtain ⟨U,sub,hu,good⟩ := primes_avoiding_minor S hp z hz D _ hm hs
  refine ⟨⟨_,_,U,fun p h => (good p h).1,v,pureSystem F,?_,?_,?_,?_⟩⟩
  · rw [hP]
    exact eq ℂ (by exact_mod_cast hz)
  · rw [hP]
    exact pureSystem_eq ℂ F
  · intro b hb p hpu
    letI : Fact p.Prime := ⟨(good p hpu).1⟩
    obtain ⟨g,hg,hb'⟩ := lift p (sub hpu) b hb
    exact stable_of_pure_columns p b v (equationSpace (ZMod p) F) g
      (eq (ZMod p) (good p hpu).2) hg hb'
  · refine manyTestsSmall (pureSystem F) v (A := A) (B := B) ?_ ?_ ht hd hu
    · intro l i
      rw [← Int.natCast_natAbs]
      exact_mod_cast pureSystem_size F A ha l i
    · intro j i
      rw [← Int.natCast_natAbs]
      exact_mod_cast hv j i

end
end Q484.JointCrystal

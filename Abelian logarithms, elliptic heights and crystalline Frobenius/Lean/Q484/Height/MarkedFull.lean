import Q484.Height.DualKummer
import Q484.Height.MarkedBasis

namespace Q484.Height
open Q484.Crystal

variable {E Γ I : Type} [AddCommGroup E] [Group Γ] [DistribMulAction Γ E]
  [LinearOrder I] [Fintype I] (N : ℕ) [Fact N.Prime] (R Q : E) (hQ : N • Q = R)
  (fixed : ∀ g : Γ, g • R = R)

/-- §6, marked-action lemma, unipotent part. Work over the pure
torsion field, with the two copies of pure torsion therefore fixed.
Only the projected Kummer differences and the dual pairing are used. -/
theorem marked_full_image (b : killedBy N E ≃+ TorsionCoords I N)
    (e : ZMod N) (he : e ≠ 0) (n : ℤ) (hn : (n : ZMod N) ≠ 0) (ht : (2 : ZMod N) ≠ 0)
    (kummer : Function.Surjective (fun g : Γ => (b (divisionCocycle N R Q hQ fixed g)).1))
    (duality : ∀ (g : Γ) (z : killedBy N E) (p : PairIndex I)
      (x : ZMod N) (w : ZMod N × ZMod N),
      characterPair e p (b (torsionTranslate N g z)) x
        (w + x • (b (divisionCocycle N R Q hQ fixed g)).1 p.val.2) =
          characterPair e p (b z) x w) :
    ∃ (hq : N • (n • Q) = n • R) (fixed' : ∀ g : Γ, g • (n • R) = n • R),
      ∀ (u : I → ZMod N × ZMod N) (c : PairIndex I → ZMod N), ∃ g : Γ,
        ∀ y, withPureCopies (markedInBasis N (n • R) fixed'
          (mOneBasis N (n • R) (n • Q) hq b)) g y =
          heisenberg e (n : ZMod N) u c y := by
  obtain ⟨hq,fixed',lifts⟩ := dual_kummer_lifts N R Q hQ fixed b e he n kummer duality
  let B := mOneBasis N (n • R) (n • Q) hq b
  let ρ := markedInBasis N (n • R) fixed' B
  refine ⟨hq,fixed',heisenberg_full e (n : ZMod N) he hn ht (withPureCopies ρ)
    (pureCopies_lifts e (n : ZMod N) ρ ?_)⟩
  intro u
  obtain ⟨g,c,hg⟩ := lifts u
  refine ⟨g,c,fun x => ?_⟩
  have h := hg (B.symm x)
  change B (markedTranslate N (n • R) fixed' g (B.symm x)) =
    mOneAct e (n : ZMod N) u c (B (B.symm x)) at h
  rw [B.apply_symm_apply] at h
  exact h

end Q484.Height

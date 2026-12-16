import Q484.Height.CharacterPair
import Q484.Height.ScaledKummer

namespace Q484.Height

variable {E Γ I : Type} [AddCommGroup E] [Group Γ] [DistribMulAction Γ E]
  [LinearOrder I] (N : ℕ) [Fact N.Prime] (R Q : E) (hQ : N • Q = R)
  (fixed : ∀ g : Γ, g • R = R)

/-- The Kummer hypothesis involves only projected differences. The
characterwise duality input is the invariant pairing in the basis of
Fan–Wan, pp. 29–30. -/
theorem dual_kummer_lifts (b : killedBy N E ≃+ TorsionCoords I N)
    (e : ZMod N) (he : e ≠ 0) (n : ℤ)
    (kummer : Function.Surjective (fun g : Γ => (b (divisionCocycle N R Q hQ fixed g)).1))
    (duality : ∀ (g : Γ) (z : killedBy N E) (p : PairIndex I)
      (x : ZMod N) (w : ZMod N × ZMod N),
      characterPair e p (b (torsionTranslate N g z)) x
        (w + x • (b (divisionCocycle N R Q hQ fixed g)).1 p.val.2) =
          characterPair e p (b z) x w) :
    ∃ (hn : N • (n • Q) = n • R) (fixed' : ∀ g : Γ, g • (n • R) = n • R),
      ∀ u : I → ZMod N × ZMod N, ∃ (g : Γ) (c : PairIndex I → ZMod N), ∀ y,
        mOneBasis N (n • R) (n • Q) hn b (markedTranslate N (n • R) fixed' g y) =
          mOneAct e (n : ZMod N) u c (mOneBasis N (n • R) (n • Q) hn b y) := by
  obtain ⟨hn,fixed',_⟩ := divisionCocycle_scale N n R Q hQ fixed (1 : Γ)
  refine ⟨hn,fixed',mOneBasis_lifts N R Q hQ fixed b e n hn fixed' ?_⟩
  intro u
  obtain ⟨g,hg⟩ := kummer u
  change (b (divisionCocycle N R Q hQ fixed g)).1 = u at hg
  subst u
  exact ⟨g,rfl,fun z => characterPair_action e he _ _ _ (duality g z)⟩

end Q484.Height

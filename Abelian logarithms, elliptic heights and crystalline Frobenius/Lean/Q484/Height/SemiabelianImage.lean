import Q484.Height.GeometricPair
import Q484.Height.MixedTorsionBasis
import Q484.Height.MarkedFull

namespace Q484.Height

variable {I Γ T E A : Type} [LinearOrder I] [Fintype I] [Group Γ]
  [AddCommGroup T] [AddCommGroup E] [AddCommGroup A] [DistribMulAction Γ E]
  (N : ℕ) [Fact N.Prime]

/-- §6, the marked unipotent image over the pure torsion field.
Only the pure coordinates are fixed in advance. The pairing is tested
on the pure dual, the toric kernel, and a single dual marking.
The dual marking convention is Fan–Wan, pp. 29–30. -/
theorem semiabelian_image (i : T →+ E) (p : E →+ A)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (exactness : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (divides : Function.Surjective (fun z : T => N • z))
    (torus : killedBy N T ≃+ (PairIndex I → ZMod N))
    (elliptic : killedBy N A ≃+ (I → ZMod N × ZMod N))
    (R Q : E) (hQ : N • Q = R) (fixed : ∀ g : Γ, g • R = R)
    (e : ZMod N) (he : e ≠ 0) (n : ℤ) (hn : (n : ZMod N) ≠ 0) (ht : (2 : ZMod N) ≠ 0)
    (pair : PairIndex I → killedBy N E →+ ((ZMod N × (ZMod N × ZMod N)) →+ ZMod N))
    (weil : ∀ j y w, pair j y (0,w) =
      e * markDet (elliptic (torsionProjection N p y) j.val.1) w)
    (toric : ∀ j z, pair j (torsionProjection N i z) (1,0) = -torus z j)
    (pure : ∀ (g : Γ) y, torsionProjection N p (torsionTranslate N g y) = torsionProjection N p y)
    (kummer : Function.Surjective (fun g : Γ =>
      elliptic (torsionProjection N p (divisionCocycle N R Q hQ fixed g))))
    (dual : ∀ (g : Γ) j y, pair j (torsionTranslate N g y)
      (1,elliptic (torsionProjection N p (divisionCocycle N R Q hQ fixed g)) j.val.2) =
        pair j y (1,0)) :
    ∃ (b : killedBy N E ≃+ TorsionCoords I N) (hq : N • (n • Q) = n • R)
      (fixed' : ∀ g : Γ, g • (n • R) = n • R),
      (∀ y, (b y).1 = elliptic (torsionProjection N p y)) ∧
      (∀ z, b (torsionProjection N i z) = (0,torus z)) ∧
      ∀ (u : I → ZMod N × ZMod N) (c : PairIndex I → ZMod N), ∃ g : Γ,
        ∀ y, withPureCopies (markedInBasis N (n • R) fixed'
          (mOneBasis N (n • R) (n • Q) hq b)) g y =
          heisenberg e (n : ZMod N) u c y := by
  obtain ⟨b,hb,hc⟩ := mixed_torsion_basis N i p hi hp exactness divides torus elliptic
  have surj : Function.Surjective (fun g : Γ => (b (divisionCocycle N R Q hQ fixed g)).1) := by
    simpa only [hb] using kummer
  have htor (j : PairIndex I) (y : killedBy N E) (hy : (b y).1 = 0) :
      pair j y (1,0) = -(b y).2 j := by
    rw [hb,map_eq_zero_iff elliptic elliptic.injective] at hy
    obtain ⟨z,rfl⟩ := ((toric_torsion_exact N i p hi hp exactness divides).2.2 y).mp hy
    rw [hc,toric]
  have h := marked_full_image N R Q hQ fixed b e he n hn ht surj
  have hd : ∀ (g : Γ) (z : killedBy N E) (j : PairIndex I)
      (x : ZMod N) (w : ZMod N × ZMod N),
      characterPair e j (b (torsionTranslate N g z)) x
        (w + x • (b (divisionCocycle N R Q hQ fixed g)).1 j.val.2) =
          characterPair e j (b z) x w := by
    intro g z j x w
    refine characterPair_from_dual b e j (pair j) ?_ (htor j) z _ _ ?_ ?_ x w
    · intro y v
      rw [hb,weil]
    · rw [hb,hb,pure]
    · rw [hb,dual]
  obtain ⟨hq,fixed',full⟩ := h hd
  exact ⟨b,hq,fixed',hb,hc,full⟩

end Q484.Height

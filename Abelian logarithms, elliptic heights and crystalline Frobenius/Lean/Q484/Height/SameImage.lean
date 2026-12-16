import Q484.Height.BasisShear
import Q484.Height.PureEquivalence
import Q484.Height.MarkedBasis

namespace Q484.Height

variable {E I Γ : Type} [AddCommGroup E] [LinearOrder I] [Group Γ] [DistribMulAction Γ E]
  (N : ℕ) [Fact N.Prime] (P : E) (fixed : ∀ g : Γ, g • P = P)

theorem marked_basis_conjugate (b b' : MarkedDivision N P ≃ MOneCoords I (ZMod N))
    (F : Equiv.Perm (MOneCoords I (ZMod N))) (eq : ∀ x, b' x = F (b x))
    (g : Γ) (y : MOneCoords I (ZMod N)) :
    markedInBasis N P fixed b' g y = F (markedInBasis N P fixed b g (F.symm y)) := by
  have inv : b'.symm y = b.symm (F.symm y) := by
    apply b'.injective
    rw [b'.apply_symm_apply,eq,b.apply_symm_apply,F.apply_symm_apply]
  change b' (markedTranslate N P fixed g (b'.symm y)) =
    F (b (markedTranslate N P fixed g (b.symm (F.symm y))))
  rw [inv,eq]

/-- Recover the full image in an arbitrary division basis inducing
the same bases on the abelian quotient and the toric kernel. -/
theorem same_marked_image (Q Q' : E) (hQ : N • Q = P) (hQ' : N • Q' = P)
    (b b' : killedBy N E ≃+ TorsionCoords I N)
    (base : ∀ t, (b' t).1 = (b t).1)
    (torus : ∀ t, (b t).1 = 0 → (b' t).2 = (b t).2)
    (e n : ZMod N)
    (full : ∀ u c, ∃ g : Γ, ∀ y, withPureCopies
      (markedInBasis N P fixed (mOneBasis N P Q hQ b)) g y = heisenberg e n u c y)
    (u : I → ZMod N × ZMod N) (c : PairIndex I → ZMod N) :
    ∃ g : Γ, ∀ y, withPureCopies
      (markedInBasis N P fixed (mOneBasis N P Q' hQ' b')) g y = heisenberg e n u c y := by
  obtain ⟨a,L,b0,h⟩ := mOneBasis_shear N P Q Q' hQ hQ' b b' base torus
  let ρ := markedInBasis N P fixed (mOneBasis N P Q hQ b)
  have hs : ∀ v d, ∃ g : Γ, ∀ y, ρ g y = mOneAct e n v d y := by
    intro v d
    obtain ⟨g,hg⟩ := full v d
    exact ⟨g,(pure_iff ρ g e n v d).mp hg⟩
  obtain ⟨g,hg⟩ := centralShear_full a L b0 ρ e n hs u c
  refine ⟨g,(pure_iff _ g e n u c).mpr (fun y => ?_)⟩
  exact (marked_basis_conjugate N P fixed _ _ (centralShear a L b0) h g y).trans (hg y)

theorem graded_marked_image {Z : Type} (Q Q' : E) (hQ : N • Q = P) (hQ' : N • Q' = P)
    (b b' : killedBy N E ≃+ TorsionCoords I N)
    (p : killedBy N E → I → ZMod N × ZMod N)
    (i : Z → killedBy N E) (root : Z ≃ (PairIndex I → ZMod N))
    (hb : ∀ t, (b t).1 = p t) (hb' : ∀ t, (b' t).1 = p t)
    (hi : ∀ z, b (i z) = (0,root z)) (hi' : ∀ z, b' (i z) = (0,root z))
    (e n : ZMod N)
    (full : ∀ u c, ∃ g : Γ, ∀ y, withPureCopies
      (markedInBasis N P fixed (mOneBasis N P Q hQ b)) g y = heisenberg e n u c y)
    (u : I → ZMod N × ZMod N) (c : PairIndex I → ZMod N) :
    ∃ g : Γ, ∀ y, withPureCopies
      (markedInBasis N P fixed (mOneBasis N P Q' hQ' b')) g y = heisenberg e n u c y := by
  refine same_marked_image N P fixed Q Q' hQ hQ' b b'
    (fun t => (hb' t).trans (hb t).symm) ?_ e n full u c
  intro t ht
  obtain ⟨z,hz⟩ := root.surjective (b t).2
  have he : t = i z := by
    apply b.injective
    rw [hi,hz]
    exact Prod.ext ht rfl
  rw [he,hi,hi']

end Q484.Height


import Q484.Height.MarkedKummer

namespace Q484.Height
variable {E Γ I : Type} [AddCommGroup E] [Group Γ] [DistribMulAction Γ E]
  [LinearOrder I] (N : ℕ) [Fact N.Prime] (R Q : E) (hQ : N • Q = R)
  (fixed : ∀ g : Γ, g • R = R)

/-- Scaling only the mark leaves the dual torsion action unchanged.
The centre of the chosen Kummer lift is unrestricted. -/
theorem mOneBasis_lifts (b : killedBy N E ≃+ TorsionCoords I N)
    (e : ZMod N) (n : ℤ) (hn : N • (n • Q) = n • R)
    (fixed' : ∀ g : Γ, g • (n • R) = n • R)
    (kummer : ∀ u : I → ZMod N × ZMod N, ∃ g : Γ,
      (b (divisionCocycle N R Q hQ fixed g)).1 = u ∧
      ∀ z, b (torsionTranslate N g z) =
        ((b z).1,fun p => (b z).2 p + e * markDet ((b z).1 p.val.1) (u p.val.2))) :
    ∀ u : I → ZMod N × ZMod N, ∃ (g : Γ) (c : PairIndex I → ZMod N), ∀ y,
      mOneBasis N (n • R) (n • Q) hn b (markedTranslate N (n • R) fixed' g y) =
        mOneAct e (n : ZMod N) u c (mOneBasis N (n • R) (n • Q) hn b y) := by
  intro u
  obtain ⟨g,hu,hl⟩ := kummer u
  refine ⟨g,mOneBasis_action N (n • R) (n • Q) hn fixed' b e (n : ZMod N) g u hl ?_⟩
  intro i
  obtain ⟨_,_,hs⟩ := divisionCocycle_scale N n R Q hQ fixed g
  rw [hs,map_zsmul]
  change n • (b (divisionCocycle N R Q hQ fixed g)).1 i = _
  rw [hu]
  apply Prod.ext <;> simp [zsmul_eq_mul]

end Q484.Height

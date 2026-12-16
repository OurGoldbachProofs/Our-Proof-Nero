import Q484.Signed.CMBlockUnique

namespace Q484.Signed
universe u

/-- In a possibly infinite family, each pair of distinct blocks is
tested on its own finite set of marks. The conclusion compares the
entire triple, including its subspace and slope. -/
theorem cm_triple_unique {I F : Type*} {ι : I → Type*} {K L : Type u}
    [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    [∀ i, Nonempty (ι i)]
    (q : ∀ i, ι i → L) (H : ∀ i, Sym2 (ι i) → L)
    (hx : AlgebraicIndependent F (fun z : Σ i, ι i ⊕ Sym2 (ι i) =>
      Sum.elim (q z.1) (H z.1) z.2))
    (hk : Algebra.trdeg F K ≤ 1)
    {i j : I} {W : Submodule K (ι i → K)} {U : Submodule K (ι j → K)}
    [Nonempty (Fin (Module.finrank K W))] [Nonempty (Fin (Module.finrank K U))]
    {c d : K}
    (hw : cmFormValue (cmColumns (Module.finBasis K W)) c (q i) (H i) = 0)
    (hu : cmFormValue (cmColumns (Module.finBasis K U)) d (q j) (H j) = 0) :
    (⟨i,W,c⟩ : Σ k, Submodule K (ι k → K) × K) = ⟨j,U,d⟩ := by
  by_cases hij : i = j
  · subst j
    have hi : AlgebraicIndependent F (Sum.elim (q i) (H i)) :=
      hx.comp (Sigma.mk i) (by intro x y h; simpa using h)
    obtain ⟨hW,hc⟩ := cm_exception_unique hi hk hw hu
    subst U
    subst d
    rfl
  · let e : ((ι i ⊕ Sym2 (ι i)) ⊕ (ι j ⊕ Sym2 (ι j))) →
        (Σ k, ι k ⊕ Sym2 (ι k)) := Sum.elim (fun z => ⟨i,z⟩) (fun z => ⟨j,z⟩)
    have he : Function.Injective e := by
      rintro (x | x) (y | y) h <;> simp [e, hij, Ne.symm hij] at h ⊢ <;> assumption
    have hpair : AlgebraicIndependent F
        (Sum.elim (Sum.elim (q i) (H i)) (Sum.elim (q j) (H j))) := by
      convert hx.comp e he using 1
      funext z
      cases z <;> rfl
    exact (cm_exception_blocks hpair hk _ _ hw hu).elim

end Q484.Signed


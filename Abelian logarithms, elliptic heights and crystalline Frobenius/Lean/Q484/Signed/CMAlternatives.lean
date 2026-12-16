import Q484.Signed.CMUnique
import Q484.Signed.Matrix

namespace Q484.Signed
open MvPolynomial

variable {ι κ K L : Type*} [Field K] [Field L] [Algebra K L]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {W : Submodule K (ι → K)} {q : ι → L} {H : Sym2 ι → L}

/-- Lines 3934–3937. Joint independence over the matrix field
precludes any exceptional restriction, with arbitrary slope. -/
theorem restriction_ne_of_independent (hx : AlgebraicIndependent K (Sum.elim q H))
    (b : Module.Basis κ K W) (c : K) : cmFormValue (cmColumns b) c q H ≠ 0 := by
  obtain ⟨p,hp,ep,_⟩ := cmPolynomial (L := L) b c (cmColumns b) (fun _ _ => rfl)
  intro hz
  apply hp.ne_zero
  apply (algebraicIndependent_iff_injective_aeval.mp hx)
  rw [ep, hz, map_zero]

universe u
theorem cm_signed_alternative {F : Type*} {E M : Type u}
    [Field F] [Field E] [Field M] [Algebra F E] [Algebra F M] [Algebra E M]
    [IsScalarTower F E M] {V : Submodule E (ι → E)}
    {x : ι → M} {g : Sym2 ι → M}
    (hx : AlgebraicIndependent F (Sum.elim x g)) (hk : Algebra.trdeg F E ≤ 1)
    (b : Module.Basis κ E V) (A B a v w z : E)
    (ha : a ≠ 0) (hw : w ≠ 0) (hB : B ≠ 0) (hd : a * z - v * w ≠ 0) :
    cmFormValue (cmColumns b) (signedSlope A B a v) x g ≠ 0 ∨
    cmFormValue (cmColumns b) (signedSlope A B w z) x g ≠ 0 := by
  by_cases h : cmFormValue (cmColumns b) (signedSlope A B a v) x g = 0
  · exact Or.inr fun h' => signedSlope_ne A B a v w z ha hw hB hd
      (cm_exception_slope hx hk b h h')
  · exact Or.inl h

end Q484.Signed


import Q484.Signed.CMUnique
import Q484.Signed.CMBlocks

namespace Q484.Signed
open Matrix MvPolynomial
universe u

/-- Distinct independent marked blocks cannot both carry a vanishing
signed restriction on a positive-dimensional subspace. -/
theorem cm_exception_blocks {ι ι' κ τ F : Type*} {K L : Type u}
    [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype ι'] [DecidableEq ι'] [Nonempty ι']
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {q : ι → L} {H : Sym2 ι → L} {q' : ι' → L} {H' : Sym2 ι' → L}
    {c d : K} {W : Submodule K (ι → K)} {U : Submodule K (ι' → K)}
    (hx : AlgebraicIndependent F (Sum.elim (Sum.elim q H) (Sum.elim q' H')))
    (hk : Algebra.trdeg F K ≤ 1)
    (b : Module.Basis κ K W) (a : Module.Basis τ K U)
    (hw : cmFormValue (cmColumns b) c q H = 0)
    (hu : cmFormValue (cmColumns a) d q' H' = 0) : False := by
  obtain ⟨B,D,e,h,h',he⟩ := cm_extend_basis W b
  have hb : IsUnit B.det := by
    refine ⟨⟨B.det, D.det, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.det_mul, h, Matrix.det_one]
    · rw [← Matrix.det_mul, h', Matrix.det_one]
  obtain ⟨v,M,hs,hm,_⟩ := cmSlopeSep B hb e (show c ≠ c + 1 by simp)
  rw [cm_restrict_congruence b he] at hm
  obtain ⟨A,E,f,g,g',hf⟩ := cm_extend_basis U a
  have ha : IsUnit A.det := by
    refine ⟨⟨A.det, E.det, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.det_mul, g, Matrix.det_one]
    · rw [← Matrix.det_mul, g', Matrix.det_one]
  obtain ⟨w,N,ht,_,hn⟩ := cmSlopeSep A ha f (show d + 1 ≠ d by simp)
  rw [cm_restrict_congruence a hf] at hn
  obtain ⟨p,hp,ep,sp⟩ := cmPolynomial (L := L) b c (cmColumns b) (fun _ _ => rfl)
  obtain ⟨r,hr,er,sr⟩ := cmPolynomial (L := L) a d (cmColumns a) (fun _ _ => rfl)
  apply cm_blocks_exclusion hx hk hp hr ((ep q H).trans hw) ((er q' H').trans hu)
    (Sum.elim v (Sym2.lift ⟨fun i j => M i j, fun i j => hs.apply j i⟩))
    (Sum.elim w (Sym2.lift ⟨fun i j => N i j, fun i j => ht.apply j i⟩))
  · rw [sp v M hs]
    exact hm
  · rw [sr w N ht]
    exact hn

end Q484.Signed

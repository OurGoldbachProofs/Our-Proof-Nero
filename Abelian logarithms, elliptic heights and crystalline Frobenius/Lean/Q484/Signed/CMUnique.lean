import Q484.Signed.CMPolynomial
import Q484.Signed.CMRelations
import Q484.Signed.CMFormDet
import Q484.Signed.CMSlopeSep

namespace Q484.Signed
open Matrix MvPolynomial
universe u
variable {ι κ τ F : Type*} {K L : Type u} [Field F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype τ] [DecidableEq τ] [Nonempty τ]
  {q : ι → L} {H : Sym2 ι → L} {c d : K}
  {W U : Submodule K (ι → K)}

noncomputable def cmColumns (b : Module.Basis κ K W) : Matrix ι κ K :=
  Matrix.of fun i j => (b j).val i

theorem cm_exception_le (hx : AlgebraicIndependent F (Sum.elim q H))
    (hk : Algebra.trdeg F K ≤ 1)
    (b : Module.Basis κ K W) (a : Module.Basis τ K U)
    (hw : cmFormValue (cmColumns b) c q H = 0)
    (hu : cmFormValue (cmColumns a) d q H = 0) : W ≤ U := by
  by_contra hn
  obtain ⟨M,hs,hm,hnm⟩ := cm_separating_dets W U b a (cmColumns b) (cmColumns a)
    (fun _ _ => rfl) (fun _ _ => rfl) hn
  obtain ⟨p,hp,ep,sp⟩ := cmPolynomial (L := L) b c (cmColumns b) (fun _ _ => rfl)
  obtain ⟨r,hr,er,sr⟩ := cmPolynomial (L := L) a d (cmColumns a) (fun _ _ => rfl)
  have hz : vecMulVec (0 : ι → K) (0 : ι → K) = 0 := by
    ext i j
    simp [vecMulVec]
  apply cm_relations_exclusion hx hk hp hr ((ep q H).trans hw) ((er q H).trans hu)
    (Sum.elim (0 : ι → K) (Sym2.lift ⟨fun i j => M i j, fun i j => hs.apply j i⟩))
  · rw [sp 0 M hs, hz, smul_zero, add_zero]
    exact hm
  · rw [sr 0 M hs, hz, smul_zero, add_zero]
    exact hnm

theorem cm_exception_slope (hx : AlgebraicIndependent F (Sum.elim q H))
    (hk : Algebra.trdeg F K ≤ 1) (b : Module.Basis κ K W)
    (hw : cmFormValue (cmColumns b) c q H = 0)
    (hu : cmFormValue (cmColumns b) d q H = 0) : c = d := by
  by_contra hn
  obtain ⟨B,D,e,h,h',he⟩ := cm_extend_basis W b
  have hb : IsUnit B.det := by
    refine ⟨⟨B.det,D.det,?_,?_⟩,rfl⟩
    · rw [← Matrix.det_mul, h, Matrix.det_one]
    · rw [← Matrix.det_mul, h', Matrix.det_one]
  obtain ⟨v,M,hs,hm,hnm⟩ := cmSlopeSep B hb e hn
  rw [cm_restrict_congruence b he] at hm hnm
  obtain ⟨p,hp,ep,sp⟩ := cmPolynomial (L := L) b c (cmColumns b) (fun _ _ => rfl)
  obtain ⟨r,hr,er,sr⟩ := cmPolynomial (L := L) b d (cmColumns b) (fun _ _ => rfl)
  apply cm_relations_exclusion hx hk hp hr ((ep q H).trans hw) ((er q H).trans hu)
    (Sum.elim v (Sym2.lift ⟨fun i j => M i j, fun i j => hs.apply j i⟩))
  · rw [sp v M hs]
    exact hm
  · rw [sr v M hs]
    exact hnm

theorem cm_exception_unique (hx : AlgebraicIndependent F (Sum.elim q H))
    (hk : Algebra.trdeg F K ≤ 1)
    [Nonempty (Fin (Module.finrank K W))] [Nonempty (Fin (Module.finrank K U))]
    (hw : cmFormValue (cmColumns (Module.finBasis K W)) c q H = 0)
    (hu : cmFormValue (cmColumns (Module.finBasis K U)) d q H = 0) :
    W = U ∧ c = d := by
  have eq := le_antisymm (cm_exception_le hx hk _ _ hw hu) (cm_exception_le hx hk _ _ hu hw)
  subst U
  exact ⟨rfl, cm_exception_slope hx hk _ hw hu⟩

end Q484.Signed


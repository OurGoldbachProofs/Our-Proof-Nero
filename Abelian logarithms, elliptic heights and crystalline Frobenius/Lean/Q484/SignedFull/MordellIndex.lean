import Q484.SignedFull.MordellBasis

namespace Q484.Signed
open Module

variable (G : Type*) [AddCommGroup G] [Module.Finite ℤ G]

theorem mordell_index
    (b : Basis (Fin (finrank ℤ G)) ℤ (G ⧸ Submodule.torsion ℤ G))
    (u : Fin (finrank ℤ G) → G)
    (hu : ∀ i, (Submodule.torsion ℤ G).mkQ (u i) = b i) :
    IsCompl (Submodule.span ℤ (Set.range u)) (Submodule.torsion ℤ G) ∧
      (Submodule.span ℤ (Set.range u)).toAddSubgroup.index = Nat.card (Submodule.torsion ℤ G) := by
  let N := Submodule.torsion ℤ G
  let S := Submodule.span ℤ (Set.range u)
  let s := b.constr ℤ u
  have hs : N.mkQ.comp s = LinearMap.id := by
    apply b.ext
    intro i
    simp [s,N,hu]
  have sec (y : G ⧸ N) : N.mkQ (s y) = y := DFunLike.congr_fun hs y
  have fixed (x : G) (hx : x ∈ S) : s (N.mkQ x) = x := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      simp [s,N,hu]
    | zero => simp
    | add x y _ _ h k => rw [map_add,map_add,h,k]
    | smul a x _ h => rw [map_smul,map_smul,h]
  have mem (y : G ⧸ N) : s y ∈ S := by
    rw [← b.sum_repr y, map_sum]
    apply S.sum_mem
    intro i _
    rw [map_smul]
    apply S.smul_mem
    rw [show s (b i) = u i by simp [s]]
    exact Submodule.subset_span (show u i ∈ Set.range u from ⟨i,rfl⟩)
  have split (x : G) : x - s (N.mkQ x) ∈ N := by
    change x - s (N.mkQ x) ∈ Submodule.torsion ℤ G
    exact (Submodule.Quotient.mk_eq_zero _).mp (show N.mkQ (x - s (N.mkQ x)) = 0 by
      rw [map_sub,sec,sub_self])
  have disj : Disjoint S N := by
    apply Submodule.disjoint_def.mpr
    intro x hS hN
    have hz : N.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hN
    exact (fixed x hS).symm.trans (by rw [hz,map_zero])
  have comp : IsCompl S N := by
    refine ⟨disj, codisjoint_iff.mpr ?_⟩
    apply top_unique
    intro x _
    exact Submodule.mem_sup.mpr ⟨_,mem (N.mkQ x),_,split x,by abel⟩
  let f := S.mkQ.comp N.subtype
  have bij : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_zero f).mpr
      intro x hx
      exact Subtype.ext (Submodule.disjoint_def.mp disj x.val
        ((Submodule.Quotient.mk_eq_zero S).mp hx) x.property)
    · intro y
      obtain ⟨x,rfl⟩ := S.mkQ_surjective y
      refine ⟨⟨_,split x⟩,?_⟩
      change S.mkQ (x - s (N.mkQ x)) = S.mkQ x
      have hz : S.mkQ (s (N.mkQ x)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (mem _)
      rw [map_sub,hz,sub_zero]
  exact ⟨comp, (Nat.card_congr (Equiv.ofBijective f bij)).symm⟩

end Q484.Signed

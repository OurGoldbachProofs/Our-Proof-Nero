import Q473Plus.Exact.AtomProject
namespace Q473Plus.Exact
open Module
variable {K A : Type*} [Field K] [LieRing A] [LieAlgebra K A] [LieAlgebra.IsSemisimple K A]

theorem atom_finite [FiniteDimensional K A] : Finite (SimpleIndex K A) := by
  classical
  have ne (i : SimpleIndex K A) : ∃ x : A, x ∈ i.val ∧ x ≠ 0 := by
    by_contra! h
    exact i.property.ne_bot (bot_unique (fun x hx => show x = 0 from h x hx))
  choose v hv hn using ne
  have li : LinearIndependent K v := by
    apply linearIndependent_iff'.mpr
    intro s f hf i hi
    have e := congrArg (atomProj i) hf
    rw [map_sum,map_zero,Finset.sum_eq_single_of_mem i hi] at e
    · rw [map_smul,atom_left i (hv i)] at e
      exact (smul_eq_zero.mp e).resolve_right (hn i)
    · intro j _ h
      rw [map_smul,atom_other (Ne.symm h) (hv j),smul_zero]
  exact li.finite

theorem atom_sum [Fintype (SimpleIndex K A)] (x : A) :
    ∑ i : SimpleIndex K A, atomProj i x = x := by
  have top : (⨆ i : SimpleIndex K A, i.val) = ⊤ := by
    rw [← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := K) (L := A)]
    exact le_antisymm (iSup_le fun i => le_sSup i.property)
      (sSup_le fun U h => le_iSup (fun i : SimpleIndex K A => i.val) ⟨U,h⟩)
  have hx : x ∈ ⨆ i : SimpleIndex K A, i.val := by rw [top];trivial
  refine LieSubmodule.iSup_induction (motive := fun y => ∑ i : SimpleIndex K A, atomProj i y = y) (fun i : SimpleIndex K A => i.val) hx ?_ ?_ ?_
  · intro i y hy
    rw [Finset.sum_eq_single i]
    · exact atom_left i hy
    · exact fun j _ h => atom_other h hy
    · simp
  · simp
  · intro u v hu hv
    simp only [map_add,Finset.sum_add_distrib,hu,hv]
end Q473Plus.Exact

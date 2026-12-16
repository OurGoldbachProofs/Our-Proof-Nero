import Q473Plus.Exact.IdealInner
namespace Q473Plus.Exact
open Module
variable {K A : Type*} [Field K] [LieRing A] [LieAlgebra K A] [LieAlgebra.IsSemisimple K A]
abbrev SimpleIndex (K A : Type*) [Field K] [LieRing A] [LieAlgebra K A] :=
  {U : LieIdeal K A // IsAtom U}

theorem atom_compl (i : SimpleIndex K A) :
    IsCompl i.val.toSubmodule i.valᶜ.toSubmodule :=
  LieSubmodule.isCompl_toSubmodule.mpr isCompl_compl

noncomputable def atomProj (i : SimpleIndex K A) : Module.End K A :=
  i.val.toSubmodule.projection i.valᶜ.toSubmodule (atom_compl i)

theorem atom_left (i : SimpleIndex K A) {x : A} (hx : x ∈ i.val) : atomProj i x = x :=
  Submodule.projection_apply_of_mem_left (atom_compl i) hx

theorem atom_zero (i : SimpleIndex K A) {x : A} (hx : x ∈ i.valᶜ) : atomProj i x = 0 :=
  Submodule.projection_apply_of_mem_right (atom_compl i) hx

theorem atom_other {i j : SimpleIndex K A} (h : i ≠ j) {x : A} (hx : x ∈ j.val) :
    atomProj i x = 0 := by
  apply atom_zero
  have d : Disjoint i.val j.val := by
    by_contra nd
    exact h (Subtype.ext (le_antisymm (i.property.not_disjoint_iff_le.mp nd)
      (j.property.not_disjoint_iff_le.mp (fun e => nd e.symm))))
  exact (show j.val ≤ i.valᶜ from le_compl_iff_disjoint_right.mpr d.symm) hx

theorem atom_ad (i : SimpleIndex K A) (x y : A) :
    atomProj i ⁅x,y⁆ = ⁅x,atomProj i y⁆ := by
  obtain ⟨u,v,eq,_⟩ := Submodule.existsUnique_add_of_isCompl (atom_compl i) y
  rw [← eq,lie_add,map_add,map_add,atom_left i u.property,atom_zero i v.property,
    atom_left i (show ⁅x,u.val⁆ ∈ i.val from i.val.lie_mem u.property),
    atom_zero i (show ⁅x,v.val⁆ ∈ i.valᶜ from i.valᶜ.lie_mem v.property),add_zero,add_zero]
end Q473Plus.Exact

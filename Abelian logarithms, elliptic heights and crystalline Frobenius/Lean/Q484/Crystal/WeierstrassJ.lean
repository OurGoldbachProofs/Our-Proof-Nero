import Mathlib

namespace Q484.Crystal
open WeierstrassCurve

variable {K : Type*} [Field K]

variable (E E' : WeierstrassCurve K) [E.IsElliptic] [E'.IsElliptic]

theorem j_eq_of_change (C : VariableChange K) (h : C • E = E') : E.j = E'.j := by
  subst E'
  exact (variableChange_j E C).symm

theorem j_eq_iff_change [IsSepClosed K] :
    E.j = E'.j ↔ ∃ C : VariableChange K, C • E = E' :=
  ⟨exists_variableChange_of_j_eq E E', fun ⟨C,h⟩ => j_eq_of_change E E' C h⟩

/-- The change of variables may live over a separably closed extension,
while the equality of invariants is tested in the original field. -/
theorem j_eq_iff_geometric_change {L : Type*} [Field L] [IsSepClosed L] (f : K →+* L) :
    E.j = E'.j ↔ ∃ C : VariableChange L, C • E.map f = E'.map f := by
  rw [← j_eq_iff_change, map_j, map_j, f.injective.eq_iff]

end Q484.Crystal

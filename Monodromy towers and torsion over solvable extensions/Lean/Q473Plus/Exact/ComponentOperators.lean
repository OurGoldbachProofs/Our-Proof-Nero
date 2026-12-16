import Q473Plus.Exact.BracketColumns
open Module
namespace Q473Plus.Exact
variable {F I N V : Type} [Field F] [DecidableEq I] [AddCommGroup V] [Module F V]
def componentEval (op : I → V →ₗ[F] Module.End F (N → F)) (basis : N → N → F)
    (j : N) (l : I) : V →ₗ[F] (N → F) where
  toFun y := op l y (basis j)
  map_add' := by intro y z; rw [map_add]; rfl
  map_smul' := by intro c y; rw [map_smul]; rfl

theorem component_projection (op : I → V →ₗ[F] Module.End F (N → F)) (basis : N → N → F)
    (P : I → Module.End F V)
    (orth : ∀ i l y, op l (P i y) = if l = i then op i y else 0) :
    ∀ x i l y, componentEval op basis x l (P i y) =
      if l = i then componentEval op basis x i y else 0 := by
  intro x i l y
  change op l (P i y) (basis x) = _
  rw [orth]
  split <;> rfl

theorem component_support (op : I → V →ₗ[F] Module.End F (N → F)) (basis : N → N → F)
    (W : N → Submodule F (N → F)) (T : N → Finset I)
    (project : ∀ j, Module.End F (N → F))
    (into : ∀ j x, project j x ∈ W j)
    (coord : ∀ j x, project j x j = x j)
    (comm : ∀ j l y x, project j (op l y x) = op l y (project j x))
    (active : ∀ j l, (∃ y z, z ∈ W j ∧ op l y z ≠ 0) → l ∈ T j)
    (x l y j) (ne : componentEval op basis x l y j ≠ 0) : l ∈ T j := by
  apply active
  refine ⟨y,project j (basis x),into _ _,?_⟩
  intro eq
  apply ne
  change op l y (basis x) j = 0
  rw [← coord j (op l y (basis x)),comm,eq]
  rfl
end Q473Plus.Exact

import Q473Plus.Exact.PhaseImage
open Module Set
namespace Q473Plus.Exact
variable {F N V X : Type} [Field F] [AddCommGroup V] [Module F V] [Fintype X]
theorem bracket_columns (ev : X → V →ₗ[F] (N → F))
    (A : V →ₗ[F] Module.End F (N → F)) (x : X → N → F)
    (eval : ∀ i y, ev i y = A y (x i))
    (a : Module.End F (N → F))
    (ideal : ∀ y, a * A y - A y * a ∈ LinearMap.range A)
    (stable : ∀ i, a (x i) ∈ Submodule.span F (range x))
    (i : X) (y : V) :
    ∃ z : V, ∃ c : X → F, a (ev i y) = ev i z + ∑ t, c t • ev t y := by
  obtain ⟨z,hz⟩ := ideal y
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (stable i)
  refine ⟨z,c,?_⟩
  simp only [eval,hz,LinearMap.sub_apply,Module.End.mul_apply]
  have eq := congrArg (A y) hc
  rw [map_sum] at eq
  simp only [map_smul] at eq
  rw [eq,sub_add_cancel]

theorem moved_column (ev : X → V →ₗ[F] (N → F))
    (A : V →ₗ[F] Module.End F (N → F)) (x : X → N → F)
    (eval : ∀ i y, ev i y = A y (x i))
    (W : Submodule F (N → F)) (stable : ∀ y z, z ∈ W → A y z ∈ W)
    (moves : ∃ y z, z ∈ W ∧ z ∈ Submodule.span F (range x) ∧ A y z ≠ 0) :
    ∃ (y : V) (c : X → F), (∑ t, c t • ev t y) ∈ W ∧ (∑ t, c t • ev t y) ≠ 0 := by
  obtain ⟨y,z,mem,sp,ne⟩ := moves
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp sp
  refine ⟨y,c,?_⟩
  have eq := congrArg (A y) hc
  simp only [map_sum,map_smul] at eq
  simp only [eval,eq]
  exact ⟨stable y z mem,ne⟩
end Q473Plus.Exact

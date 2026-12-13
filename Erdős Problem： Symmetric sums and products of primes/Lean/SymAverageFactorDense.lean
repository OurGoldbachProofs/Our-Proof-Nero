import Mathlib
namespace Sym.Average
theorem dense_generator {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] (α : A) :
    ∃ a : (AddSubgroup.zmultiples α).topologicalClosure, a.val = α ∧
      DenseRange (fun n : ℤ => n • a) := by
  let K := (AddSubgroup.zmultiples α).topologicalClosure
  let a : K := ⟨α,subset_closure (AddSubgroup.mem_zmultiples α)⟩
  refine ⟨a,rfl,?_⟩
  intro x
  rw [closure_subtype]
  change x.val ∈ closure (Subtype.val '' Set.range (fun n : ℤ => n • a))
  have eq : Subtype.val '' Set.range (fun n : ℤ => n • a) = (AddSubgroup.zmultiples α : Set A) := by
    rw [← Set.range_comp]
    rfl
  rw [eq]
  exact x.property
#print axioms dense_generator
end Sym.Average

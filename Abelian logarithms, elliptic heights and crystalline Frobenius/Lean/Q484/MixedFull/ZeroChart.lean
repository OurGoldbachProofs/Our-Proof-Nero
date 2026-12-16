import Q484.Geometry.Statement

open Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

variable {K : Type} [Field K] (A : AbelianVariety K)

noncomputable def empty_abelian_chart : A.parameters (Fin 0) where
  U := ⊤
  he := trivial
  coord := fun i => Fin.elim0 i

theorem empty_abelian_chart_good_iff {I : Type} [Fintype I] [IsEmpty I]
    (C : A.parameters I) :
    A.goodParameters C ↔ Subsingleton (lieSpace A.variety A.origin) := by
  constructor
  · intro h
    exact ⟨fun _ _ => h.2.1 (Subsingleton.elim _ _)⟩
  · intro h
    refine ⟨fun i => isEmptyElim i, fun _ _ _ => h.elim _ _, ?_⟩
    intro v
    exact ⟨0, Subsingleton.elim _ _⟩

theorem trivial_abelian_dense [Subsingleton A.points] : A.cyclicDense 0 := by
  letI : TopologicalSpace A.points := schemePointZariski A.variety
  unfold AbelianVariety.cyclicDense
  intro x
  apply subset_closure
  rw [Subsingleton.elim x (0 : A.points)]
  exact (AddSubgroup.zmultiples (0 : A.points)).zero_mem

end Q484.Mixed

import Q473Plus.Exact.RestrictedBracket
namespace Q473Plus.Exact
open scoped commutatorElement
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem commutator_closure_eq (H : Subgroup G) :
    (⁅H.topologicalClosure,H.topologicalClosure⁆ : Subgroup G).topologicalClosure =
      (⁅H,H⁆ : Subgroup G).topologicalClosure := by
  refine le_antisymm ?_ (Subgroup.topologicalClosure_mono (Subgroup.commutator_mono
    (Subgroup.le_topologicalClosure _) (Subgroup.le_topologicalClosure _)))
  let T := (⁅H,H⁆ : Subgroup G).topologicalClosure
  have cl : IsClosed (T : Set G) := isClosed_closure
  apply Subgroup.topologicalClosure_minimal _ _ cl
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  have ct : Continuous (fun z : G × G => ⁅z.1,z.2⁆) := by
    simp only [commutatorElement_def]
    fun_prop
  have sub : closure ((H : Set G) ×ˢ (H : Set G)) ⊆ (fun z : G × G => ⁅z.1,z.2⁆) ⁻¹' (T : Set G) :=
    closure_minimal (fun z hz => Subgroup.le_topologicalClosure _
      (Subgroup.commutator_mem_commutator hz.1 hz.2)) (cl.preimage ct)
  rw [closure_prod_eq] at sub
  exact sub (show (x,y) ∈ closure (H : Set G) ×ˢ closure (H : Set G) from ⟨hx,hy⟩)

theorem derived_closed_step (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) :
    (Subgroup.derivedSeries G (n+1)).topologicalClosure =
      (⁅(Subgroup.derivedSeries G n).topologicalClosure,
        (Subgroup.derivedSeries G n).topologicalClosure⁆ : Subgroup G).topologicalClosure := by
  rw [commutator_closure_eq]
  rfl
end Q473Plus.Exact

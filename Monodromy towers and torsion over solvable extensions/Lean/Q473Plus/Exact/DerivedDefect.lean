import Q473Plus.Exact.RationalDerived
namespace Q473Plus.Exact
open scoped commutatorElement
variable {K A G : Type*} [Field K] [AddCommGroup A] [Module K A]
    [TopologicalSpace A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem derived_defect (X : G → A) (H : Subgroup G) (cont : ContinuousOn X (H : Set G))
    (one : X 1 = 0) (closed : IsClosed (H : Set G))
    (D : Submodule K A) (dc : IsClosed (D : Set A))
    (prod : ∀ g ∈ H, ∀ h ∈ H, X (g*h) - (X g + X h) ∈ D) :
    Submodule.span K (X '' ((⁅H,H⁆ : Subgroup G).topologicalClosure : Set G)) ≤ D := by
  have inv (x : G) (hx : x ∈ H) : X x + X x⁻¹ ∈ D := by
    have h := prod x hx x⁻¹ (H.inv_mem hx)
    simpa [one] using D.neg_mem h
  let U : Subgroup G := {
    carrier := {g | g ∈ H ∧ X g ∈ D}
    one_mem' := ⟨H.one_mem,by rw [one];exact D.zero_mem⟩
    inv_mem' := by
      intro x hx
      exact ⟨H.inv_mem hx.1,(D.add_mem_iff_right hx.2).mp (inv x hx.1)⟩
    mul_mem' := by
      intro x y hx hy
      refine ⟨H.mul_mem hx.1 hy.1,?_⟩
      simpa only [sub_add_cancel] using D.add_mem (prod x hx.1 y hy.1) (D.add_mem hx.2 hy.2) }
  have cu : IsClosed (U : Set G) := cont.preimage_isClosed_of_isClosed closed dc
  have sub : (⁅H,H⁆ : Subgroup G).topologicalClosure ≤ U := by
    apply Subgroup.topologicalClosure_minimal _ _ cu
    apply Subgroup.commutator_le.mpr
    intro g hg h hh
    have ht := H.mul_mem hg hh
    have hu := H.mul_mem ht (H.inv_mem hg)
    rw [commutatorElement_def]
    refine ⟨H.mul_mem hu (H.inv_mem hh),?_⟩
    have a := D.add_mem (D.add_mem (prod g hg h hh) (prod _ ht _ (H.inv_mem hg)))
      (prod _ hu _ (H.inv_mem hh))
    convert D.add_mem a (D.add_mem (inv g hg) (inv h hh)) using 1
    abel
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,rfl⟩
  exact (sub hg).2
end Q473Plus.Exact

import Q473Plus.Exact.Bracket

namespace Q473Plus.Exact
open scoped commutatorElement

variable {G M R : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommRing R] [AddCommGroup M] [Module R M] [TopologicalSpace M]

theorem restrictedDerivedBracket (B : M →ₗ[R] M →ₗ[R] M) (log : G → M)
    (H : Subgroup G) (I : Ideal R) (small : I ≤ Ring.jacobson R)
    (cont : ContinuousOn log (H : Set G)) (hc : IsClosed (H : Set G))
    (unit : log 1 = 0) (inv : ∀ x ∈ H, log x⁻¹ = - log x)
    (D : Submodule R M) (eq : D = bracketSpan B (Submodule.span R (log '' (H : Set G))))
    (closed : IsClosed (D : Set M)) (fg : D.FG)
    (prod : ∀ x ∈ H, ∀ y ∈ H, log x ∈ D → log y ∈ D → log (x*y) - (log x + log y) ∈ D)
    (comm : ∀ x ∈ H, ∀ y ∈ H, B (log x) (log y) - log ⁅x,y⁆ ∈ I • D) :
    Submodule.span R (log '' ((⁅H,H⁆ : Subgroup G).topologicalClosure : Set G)) = D := by
  let K : Subgroup G := {
    carrier := {x | x ∈ H ∧ log x ∈ D}
    one_mem' := ⟨H.one_mem,by rw [unit]; exact D.zero_mem⟩
    inv_mem' := by
      intro x hx
      refine ⟨H.inv_mem hx.1,?_⟩
      rw [inv x hx.1]
      exact D.neg_mem hx.2
    mul_mem' := by
      intro x y hx hy
      refine ⟨H.mul_mem hx.1 hy.1,?_⟩
      simpa only [sub_add_cancel] using D.add_mem (prod x hx.1 y hy.1 hx.2 hy.2) (D.add_mem hx.2 hy.2) }
  have ck : IsClosed (K : Set G) := cont.preimage_isClosed_of_isClosed hc closed
  have incl : (⁅H,H⁆ : Subgroup G).topologicalClosure ≤ K := by
    apply Subgroup.topologicalClosure_minimal _ _ ck
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    have hB : B (log x) (log y) ∈ D := by
      rw [eq]
      exact Submodule.subset_span ⟨log x,Submodule.subset_span ⟨x,hx,rfl⟩,
        log y,Submodule.subset_span ⟨y,hy,rfl⟩,rfl⟩
    have sub : I • D ≤ D := Submodule.smul_le_right
    refine ⟨?_,?_⟩
    · rw [commutatorElement_def]
      exact H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)
    simpa only [sub_sub_cancel] using D.sub_mem hB (sub (comm x hx y hy))
  rw [eq]
  apply exactBracket B _ _ I small (eq ▸ fg)
  · rintro _ ⟨x,hx,rfl⟩
    rw [← eq]
    exact (incl hx).2
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    refine ⟨log ⁅x,y⁆,⟨⁅x,y⁆,?_,rfl⟩,?_⟩
    · exact Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hx hy)
    · rw [← eq]
      exact comm x hx y hy

end Q473Plus.Exact

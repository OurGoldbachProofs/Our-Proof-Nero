import Q473Plus.Exact.Bracket

namespace Q473Plus.Exact
open scoped commutatorElement

variable {G M R : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommRing R] [AddCommGroup M] [Module R M] [TopologicalSpace M]

theorem closedDerivedBracket (B : M →ₗ[R] M →ₗ[R] M) (log : G → M)
    (H : Subgroup G) (I : Ideal R) (small : I ≤ Ring.jacobson R)
    (cont : Continuous log) (unit : log 1 = 0) (inv : ∀ x, log x⁻¹ = - log x)
    (D : Submodule R M) (eq : D = bracketSpan B (Submodule.span R (log '' (H : Set G))))
    (closed : IsClosed (D : Set M)) (fg : D.FG)
    (prod : ∀ x y, log x ∈ D → log y ∈ D → log (x*y) - (log x + log y) ∈ D)
    (comm : ∀ x ∈ H, ∀ y ∈ H, B (log x) (log y) - log ⁅x,y⁆ ∈ I • D) :
    Submodule.span R (log '' ((⁅H,H⁆ : Subgroup G).topologicalClosure : Set G)) = D := by
  let K : Subgroup G := {
    carrier := {x | log x ∈ D}
    one_mem' := by change log 1 ∈ D; rw [unit]; exact D.zero_mem
    inv_mem' := by
      intro x hx
      change log x⁻¹ ∈ D
      rw [inv]
      exact D.neg_mem hx
    mul_mem' := by
      intro x y hx hy
      change log (x*y) ∈ D
      simpa only [sub_add_cancel] using D.add_mem (prod x y hx hy) (D.add_mem hx hy) }
  have ck : IsClosed (K : Set G) := closed.preimage cont
  have incl : (⁅H,H⁆ : Subgroup G).topologicalClosure ≤ K := by
    apply Subgroup.topologicalClosure_minimal _ _ ck
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    have hB : B (log x) (log y) ∈ D := by
      rw [eq]
      exact Submodule.subset_span ⟨log x,Submodule.subset_span ⟨x,hx,rfl⟩,
        log y,Submodule.subset_span ⟨y,hy,rfl⟩,rfl⟩
    have sub : I • D ≤ D := Submodule.smul_le_right
    change log ⁅x,y⁆ ∈ D
    simpa only [sub_sub_cancel] using D.sub_mem hB (sub (comm x hx y hy))
  rw [eq]
  apply exactBracket B _ _ I small (eq ▸ fg)
  · rintro _ ⟨x,hx,rfl⟩
    rw [← eq]
    exact incl hx
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    refine ⟨log ⁅x,y⁆,⟨⁅x,y⁆,?_,rfl⟩,?_⟩
    · exact Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hx hy)
    · rw [← eq]
      exact comm x hx y hy

end Q473Plus.Exact

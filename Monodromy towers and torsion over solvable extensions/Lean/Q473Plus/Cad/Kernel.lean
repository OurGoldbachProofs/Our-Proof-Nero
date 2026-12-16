import Mathlib

namespace Q473Plus.Cad

variable {G : Type*} [Group G]

/-- The sheet stabilizer need not be normal. -/
theorem normal_fixes_sheets {N H : Subgroup G} [hN : N.Normal]
    (hle : N ≤ H) {n : G} (hn : n ∈ N) (q : G ⧸ H) : n • q = q := by
  rw [← QuotientGroup.out_eq' q]
  change (QuotientGroup.mk (n * q.out) : G ⧸ H) = QuotientGroup.mk q.out
  symm
  apply QuotientGroup.eq.mpr
  apply hle
  simpa only [inv_inv, mul_assoc] using hN.conj_mem n hn q.out⁻¹

/-- Conjugates of a single loop by the specified subgroup. -/
def loopConjugates (U : Subgroup G) (δ : G) : Set G :=
  {x | ∃ u ∈ U, u * δ * u⁻¹ = x}

theorem conjugate_generated {U : Subgroup G} {δ u x : G} (hu : u ∈ U)
    (hx : x ∈ Subgroup.closure (loopConjugates U δ)) :
    u * x * u⁻¹ ∈ Subgroup.closure (loopConjugates U δ) := by
  have h : Subgroup.closure (loopConjugates U δ) ≤
      (Subgroup.closure (loopConjugates U δ)).comap (MulAut.conj u).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨v, hv, rfl⟩
    change u * (v * δ * v⁻¹) * u⁻¹ ∈ Subgroup.closure (loopConjugates U δ)
    apply Subgroup.subset_closure
    exact ⟨u * v, U.mul_mem hu hv, by group⟩
  exact h hx

variable [TopologicalSpace G] [IsTopologicalGroup G]

def closedLoopGroup (U : Subgroup G) (δ : G) : Subgroup G :=
  (Subgroup.closure (loopConjugates U δ)).topologicalClosure

theorem closedLoopGroup_le {U H : Subgroup G} {δ : G} (hH : IsClosed (H : Set G))
    (h : ∀ u ∈ U, u * δ * u⁻¹ ∈ H) : closedLoopGroup U δ ≤ H := by
  refine Subgroup.topologicalClosure_minimal _ ?_ hH
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

theorem conjugate_closedLoopGroup {U : Subgroup G} {δ u x : G} (hu : u ∈ U)
    (hx : x ∈ closedLoopGroup U δ) : u * x * u⁻¹ ∈ closedLoopGroup U δ := by
  have hc : IsClosed {a : G | u * a * u⁻¹ ∈ closedLoopGroup U δ} :=
    (Subgroup.closure (loopConjugates U δ)).isClosed_topologicalClosure.preimage
      (show Continuous (fun a : G => u * a * u⁻¹) by fun_prop)
  refine closure_minimal (s := (Subgroup.closure (loopConjugates U δ) : Set G)) ?_ hc hx
  intro a ha
  exact (Subgroup.closure (loopConjugates U δ)).le_topologicalClosure
    (conjugate_generated hu ha)

theorem normalizes_closedLoopGroup (U : Subgroup G) (δ : G) :
    U ≤ Subgroup.normalizer (closedLoopGroup U δ : Set G) := by
  intro u hu x
  constructor
  · exact conjugate_closedLoopGroup hu
  · intro hx
    have h := conjugate_closedLoopGroup (U.inv_mem hu) hx
    rwa [show u⁻¹ * (u * x * u⁻¹) * (u⁻¹)⁻¹ = x by group] at h

end Q473Plus.Cad

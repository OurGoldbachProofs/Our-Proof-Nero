import Q473Plus.Cad.FixedObstruction
import Q473Plus.Cad.Factors
import Q473Plus.Cad.Center

open Set Filter Topology

namespace Q473Plus.Cad

variable {k A G L : Type*} [NontriviallyNormedField k] [Algebra ℚ k]
  [NormedRing A] [NormedAlgebra k A] [Algebra ℚ A] [IsScalarTower ℚ k A]
  [CompleteSpace A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [LieRing L] [LieAlgebra ℚ L]
  [LieAlgebra.IsSemisimple ℚ L]

theorem loop_power_obstruction (ρ : G →* Aˣ)
    (hLie : ∀ K : Subgroup G, IsClosed (K : Set G) →
      ∃ N : Submodule k A, IsClosed (N : Set A) ∧ ∀ Y, Y ∈ N ↔ groupTangent k ρ K Y)
    (hb : ∀ V ∈ 𝓝 (1 : G), ∃ U : Subgroup G, IsOpen (U : Set G) ∧ (U : Set G) ⊆ V)
    (γ : G) (H : Subgroup G) (hc : IsClosed (H : Set G))
    (hst : ∀ g : G, ∀ Y ∈ tangentCore k ρ H, adjointMatrix ρ g Y ∈ tangentCore k ρ H)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (htop : ∀ x, groupTangent k ρ ⊤ (f x))
    (D : LieIdeal ℚ L) (hd : ∀ x, x ∈ D ↔ f x ∈ tangentCore k ρ H)
    (action : L → L) (hact : ∀ x, f (action x) = adjointMatrix ρ γ (f x))
    (T : Equiv.Perm (retainedSum D)) (hT : ∀ x, (T x).val = action x.val)
    (a : ℕ) (hne : T ^ a ≠ 1) :
    ¬(interior (conjugacyEvent (γ ^ a) H)).Nonempty := by
  have he (m : ℕ) (x : retainedSum D) : ((T ^ m) x).val = action^[m] x.val := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hT, ih, Function.iterate_succ_apply']
  have hpow (m : ℕ) (x : L) : f (action^[m] x) = adjointMatrix ρ (γ ^ m) (f x) := by
    induction m with
    | zero => simp [adjointMatrix]
    | succ m ih => rw [Function.iterate_succ_apply', hact, ih, pow_succ', adjointMatrix_mul]
  refine fixed_event_no_interior ρ hLie hb (γ ^ a) H hc hst f hbr htop
    (fun i : visibleFactors D => i.val) (fun i => i.property.1) ?_
    (ideal_center_zero (retainedSum D)) (action^[a]) ?_ (hpow a) ?_
  · intro i
    obtain ⟨x, hx, hn⟩ := retained_witness D i
    exact ⟨x, hx, fun hm => hn ((hd x).2 hm)⟩
  · intro x hx
    exact (he a ⟨x, hx⟩) ▸ ((T ^ a) ⟨x, hx⟩).property
  · by_contra! h
    apply hne
    ext x
    exact (he a x).trans (h x.val x.property)

end Q473Plus.Cad

import Q484.Curve.SigmaOrbitSum
import Q484.Curve.SigmaSimpleProjection

namespace Q484.Curve
open Module
set_option maxHeartbeats 900000

theorem sigmaOrbitRigidity {G F E D σ : Type*} [Group G] [Field F] [CharZero F]
    [Ring E] [Algebra ℚ E] [FiniteDimensional ℚ E] [DivisionRing D] [Algebra ℚ D]
    {n g : ℕ} [NeZero n] (a : σ → ℕ)
    (T : (Fin g → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F))
    (ρ : E →+* Module.End F (Fin g → F)) (inc : D →ₐ[ℚ] E)
    (act : G →* (E ≃ₐ[ℚ] E))
    (fixed : ∀ x, (∀ τ, act τ x = x) ↔ x ∈ inc.range)
    (fin : ∀ e, (Set.range fun τ => act τ e).Finite)
    (reg : ∀ u : E, u ≠ 0 → ∃ v, u * v ≠ 0 ∧ (u*v)*(u*v) = u*v)
    (transport : ∀ τ t, ∃ s, a s = a t ∧ ∀ u : E,
      (∀ x, simpleProjection a T s (ρ u x) = 0) →
        ∀ x, simpleProjection a T t (ρ (act τ u) x) = 0)
    (t : σ) (ht : 0 < a t) (u : E)
    (hu : ∀ s, a s = a t → ∀ x, simpleProjection a T s (ρ u x) = 0) : u = 0 := by
  by_contra hn
  obtain ⟨v,hv,he⟩ := reg u hn
  have hp : simpleProjection a T t ≠ 0 := by
    letI : NeZero (a t) := ⟨ht.ne'⟩
    obtain ⟨z,hz⟩ := exists_ne (0 : Matrix (Fin n) (Fin (a t)) F)
    obtain ⟨x,hx⟩ := simpleProjection_surjective a T t z
    intro h
    rw [h,LinearMap.zero_apply] at hx
    exact hz hx.symm
  refine sigmaOrbitSum act (u*v) he hv (fin _) ρ (simpleProjection a T t) hp ?_
    (sigmaOrbitFixedUnit act inc fixed)
  intro τ
  obtain ⟨s,hs,move⟩ := transport τ t
  apply LinearMap.ext
  intro x
  exact move (u*v) (fun y => by rw [map_mul,Module.End.mul_apply,hu s hs]) x

end Q484.Curve

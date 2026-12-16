import Q484.Readout.CDKernel
import Q484.Mixed.Points

namespace Q484.Readout
open Q484.Geometry Q484.Mixed
open scoped CategoryTheory.MonObj

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

/-- Lower inclusion of Checcoli–Dill, Theorem 17, restricted to the
marked product point and its indicated division point. -/
def CDLower (A : AbelianVariety K) (R : A.points) (Q : A.pointsOver Ω)
    (N c : ℕ) (endos : Set (productPoints A Unit Ω →+ productPoints A Unit Ω)) : Prop :=
  N • ((Q, 0) : productPoints A Unit Ω) = extendMarked A Unit (R, 0) →
  ∀ x : productPoints A Unit Ω, N • x = 0 →
    (∀ f ∈ endos, f (A.extend Ω R, 0) = 0 → f x = 0) →
    ∃ σ : Ω ≃ₐ[K] Ω, (∀ y : productPoints A Unit Ω, N • y = 0 → act A Unit σ y = y) ∧
      act A Unit σ (Q, 0) - (Q, 0) = c • x

theorem cd_project (A : AbelianVariety K) (R : A.points) (Q : A.pointsOver Ω)
    (N c : ℕ) (hQ : N • Q = A.extend Ω R)
    (endos : Set (productPoints A Unit Ω →+ productPoints A Unit Ω))
    (dense : ∀ f ∈ endos, f (A.extend Ω R, 0) = 0 → ∀ a : A.pointsOver Ω, f (a, 0) = 0)
    (proj : cdSecondProjection ∈ endos) (lower : CDLower A R Q N c endos) :
    ∀ t : A.pointsOver Ω, N • t = 0 → ∃ σ : Ω ≃ₐ[K] Ω,
      (∀ y : A.pointsOver Ω, N • y = 0 → σ • y = y) ∧ σ • Q = Q + c • t := by
  have hdiv : N • ((Q, 0) : productPoints A Unit Ω) = extendMarked A Unit (R, 0) := by
    apply Prod.ext
    · exact hQ
    · change N • (0 : Additive (Unit → Ωˣ)) = _
      rw [smul_zero]
      exact (congrArg Prod.snd (map_zero (extendMarked (L := Ω) A Unit))).symm
  have tors (y : A.pointsOver Ω) (hy : N • y = 0) :
      N • ((y, 0) : productPoints A Unit Ω) = 0 :=
    Prod.ext hy (smul_zero N)
  intro t ht
  obtain ⟨σ, hfix, hmove⟩ := lower hdiv (t, 0) (tors t ht)
    ((cdKernel_iff _ endos dense proj (t, 0)).mpr rfl)
  refine ⟨σ, fun y hy => congrArg Prod.fst (hfix (y, 0) (tors y hy)), ?_⟩
  have he : σ • Q - Q = c • t := congrArg Prod.fst hmove
  rw [sub_eq_iff_eq_add.mp he, add_comm]

end Q484.Readout

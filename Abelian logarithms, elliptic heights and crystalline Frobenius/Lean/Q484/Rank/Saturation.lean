import Q484.Rank.CanonicalRows

namespace Q484.Rank
open Q484.Geometry
open scoped CategoryTheory.MonObj

variable (A : AbelianVariety ℚ) (K : Type) [Field K] [Algebra ℚ K]

def EndSaturated : Prop :=
  ∀ (u : AddMonoid.End (A.pointsOver K)) (n : ℕ), 0 < n →
    n • u ∈ endRing A K → u ∈ endRing A K

theorem canonicalRows_saturated (ι₁ : Type*) [DecidableEq ι₁]
    (hs : EndSaturated A K) (f : (ι₁ → A.pointsOver K) →+ A.pointsOver K)
    (n : ℕ) (hn : 0 < n) (hf : n • f ∈ canonicalRows A K ι₁) :
    f ∈ canonicalRows A K ι₁ := by
  intro i
  apply hs _ n hn
  have he : n • rowComponent f i = rowComponent (n • f) i := by
    apply AddMonoidHom.ext
    intro x
    simp only [rowComponent, AddMonoidHom.comp_apply, AddMonoidHom.smul_apply]
  exact (congrArg (fun u : AddMonoid.End (A.pointsOver K) => u ∈ endRing A K) he).mpr (hf i)

/-- The integral multiple of the proposed inverse must already be algebraic
over the base. Equivariance by itself is not a certificate of algebraicity. -/
theorem endInverse_of_saturated (hs : EndSaturated A K) (s : endRing A K)
    (u : AddMonoid.End (A.pointsOver K)) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hu : m • u ∈ endRing A K)
    (hl : s.val * u = n • (1 : AddMonoid.End (A.pointsOver K)))
    (hr : u * s.val = n • (1 : AddMonoid.End (A.pointsOver K))) :
    ∃ (t : endRing A K) (d : ℕ), 0 < d ∧
      s * t = d • (1 : endRing A K) ∧ t * s = d • (1 : endRing A K) := by
  refine ⟨⟨u, hs u m hm hu⟩, n, hn, ?_, ?_⟩
  · exact Subtype.ext hl
  · exact Subtype.ext hr

end Q484.Rank

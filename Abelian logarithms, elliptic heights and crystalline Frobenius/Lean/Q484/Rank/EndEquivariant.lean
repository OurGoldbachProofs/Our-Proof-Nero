import Q484.Rank.EndRing
import Q484.Geometry.Galois

namespace Q484.Rank
open Q484.Geometry
open scoped CategoryTheory.MonObj

variable (A : AbelianVariety ℚ) (K : Type) [Field K] [Algebra ℚ K]

theorem endRing_equivariant (s : endRing A K) (σ : K ≃ₐ[ℚ] K) (x : A.pointsOver K) :
    s.val (σ • x) = σ • s.val x := by
  obtain ⟨f, hf, he⟩ := s.property
  rw [he, he]
  exact congrArg Additive.ofMul (CategoryTheory.Category.assoc (galoisArrow σ) x.toMul f)

/-- A factor of multiplication through a surjective rational isogeny
is equivariant even before its geometricity has been established. -/
theorem endRing_factor_equivariant (s : endRing A K) (hsurj : Function.Surjective s.val)
    (u : AddMonoid.End (A.pointsOver K)) (n : ℕ) (hu : ∀ x, u (s.val x) = n • x)
    (σ : K ≃ₐ[ℚ] K) (x : A.pointsOver K) :
    u (σ • x) = σ • u x := by
  obtain ⟨y, rfl⟩ := hsurj x
  rw [← endRing_equivariant A K s σ y, hu, hu]
  exact (map_nsmul (restrictPoints A.variety (galoisArrow σ)) n y).symm

theorem endRing_factor_of_descent (geometricEnd : Set (AddMonoid.End (A.pointsOver K)))
    (hiso : ∀ s : endRing A K, s ≠ 0 → Function.Surjective s.val ∧ Finite s.val.ker)
    (hgeomFactor : ∀ s : endRing A K, s ≠ 0 → ∀ (u : AddMonoid.End (A.pointsOver K)) (n : ℕ),
      (∀ x, u (s.val x) = n • x) → u ∈ geometricEnd)
    (hdesc : ∀ u ∈ geometricEnd, (∀ (σ : K ≃ₐ[ℚ] K) x, u (σ • x) = σ • u x) → u ∈ endRing A K) :
    ∀ s : endRing A K, s ≠ 0 → ∀ (u : AddMonoid.End (A.pointsOver K)) (n : ℕ),
      (∀ x, u (s.val x) = n • x) → u ∈ endRing A K := by
  intro s hs u n hu
  exact hdesc u (hgeomFactor s hs u n hu)
    (endRing_factor_equivariant A K s (hiso s hs).1 u n hu)

end Q484.Rank

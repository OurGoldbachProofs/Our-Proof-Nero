import Q484.Rank.EndRing
import Q484.Rank.Descent
import Q484.Geometry.Row

namespace Q484.Rank
open Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section

variable (A : AbelianVariety ℚ) (K : Type) [Field K] [Algebra ℚ K]
    (ι₁ : Type*) [DecidableEq ι₁]

def rowsOver {P : Type*} [AddCommGroup P] (S : Subring (AddMonoid.End P)) :
    AddSubgroup ((ι₁ → P) →+ P) where
  carrier := {f | ∀ i, rowComponent f i ∈ S}
  zero_mem' := by
    intro i
    have h : rowComponent (0 : (ι₁ → P) →+ P) i = 0 := by ext; rfl
    rw [h]
    exact S.zero_mem
  add_mem' := by
    intro f g hf hg i
    have h : rowComponent (f + g) i = rowComponent f i + rowComponent g i := by ext; rfl
    rw [h]
    exact S.add_mem (hf i) (hg i)
  neg_mem' := by
    intro f hf i
    have h : rowComponent (-f) i = -rowComponent f i := by ext; rfl
    rw [h]
    exact S.neg_mem (hf i)

def canonicalRows : AddSubgroup ((ι₁ → A.pointsOver K) →+ A.pointsOver K) :=
  rowsOver ι₁ (endRing A K)

theorem canonicalRows_projection (i : ι₁) :
    detectorProjection i ∈ canonicalRows A K ι₁ := by
  intro j
  by_cases h : j = i
  · have he : rowComponent (detectorProjection i : (ι₁ → A.pointsOver K) →+ A.pointsOver K) j =
        (1 : AddMonoid.End (A.pointsOver K)) := by
      apply AddMonoidHom.ext
      intro x
      change (if j = i then x else 0) = x
      exact if_pos h
    rw [he]
    exact (endRing A K).one_mem
  · have he : rowComponent (detectorProjection i : (ι₁ → A.pointsOver K) →+ A.pointsOver K) j =
        (0 : AddMonoid.End (A.pointsOver K)) := by
      apply AddMonoidHom.ext
      intro x
      change (if j = i then x else 0) = 0
      exact if_neg h
    rw [he]
    exact (endRing A K).zero_mem

/-- A single-factor descent theorem suffices for all equivariant geometric rows. -/
theorem canonicalRows_descent {G : Type*} [Group G] [DistribMulAction G (A.pointsOver K)]
    (geometric : AddSubgroup ((ι₁ → A.pointsOver K) →+ A.pointsOver K))
    (geometricEnd : Set (AddMonoid.End (A.pointsOver K)))
    (hgeom : ∀ f ∈ geometric, ∀ i, rowComponent f i ∈ geometricEnd)
    (hdesc : ∀ u ∈ geometricEnd, (∀ (σ : G) x, u (σ • x) = σ • u x) → u ∈ endRing A K) :
    ∀ f ∈ geometric, (∀ (σ : G) x, f (σ • x) = σ • f x) → f ∈ canonicalRows A K ι₁ := by
  intro f hf he i
  apply hdesc _ (hgeom f hf i)
  intro σ x
  change f (fun j => if i = j then σ • x else 0) =
    σ • f (fun j => if i = j then x else 0)
  rw [← he]
  congr 1
  funext j
  by_cases h : i = j <;> simp [h]

end
end Q484.Rank

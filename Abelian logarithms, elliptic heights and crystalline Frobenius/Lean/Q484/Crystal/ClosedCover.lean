import Mathlib

namespace Q484.Crystal

open TopologicalSpace AlgebraicGeometry CategoryTheory

theorem closed_cover {X : Type*} [TopologicalSpace X] [JacobsonSpace X]
    (U V : Opens X) (h : ∀ x : X, IsClosed {x} → x ∈ U ∨ x ∈ V) :
    U ⊔ V = ⊤ := by
  apply top_unique
  intro x _
  by_contra hx
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints
    (show ((↑(U ⊔ V) : Set X)ᶜ).Nonempty from ⟨x,hx⟩)
    (U ⊔ V).isOpen.isClosed_compl.isLocallyClosed
  exact hy (h y hc)

theorem scheme_closed_cover {K : Type*} [Field K]
    (A : Over (Spec (.of K))) [LocallyOfFiniteType A.hom]
    (U V : A.left.Opens)
    (h : ∀ x : A.left, IsClosed {x} → x ∈ U ∨ x ∈ V) :
    U ⊔ V = ⊤ := by
  have : JacobsonSpace ↥A.left := LocallyOfFiniteType.jacobsonSpace A.hom
  exact closed_cover U V h

/-- A Bool-indexed cover for use with sheaf gluing. -/
theorem scheme_closed_cover_iSup {K : Type*} [Field K]
    (A : Over (Spec (.of K))) [LocallyOfFiniteType A.hom]
    (U V : A.left.Opens)
    (h : ∀ x : A.left, IsClosed {x} → x ∈ U ∨ x ∈ V) :
    (⨆ b : Bool, if b then U else V) = ⊤ := by
  apply top_unique
  rw [← scheme_closed_cover A U V h]
  exact sup_le (le_iSup (fun b : Bool => if b then U else V) true)
    (le_iSup (fun b : Bool => if b then U else V) false)

end Q484.Crystal

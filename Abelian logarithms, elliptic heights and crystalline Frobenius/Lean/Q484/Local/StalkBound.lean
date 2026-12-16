import Mathlib

namespace Q484.Local
open CategoryTheory AlgebraicGeometry Order TopologicalSpace Topology
open scoped ENat

theorem stalkBoundJacobson (X : Scheme) [JacobsonSpace ↥X] {d : WithBot ℕ∞}
    (h : ∀ x : X, x ∈ closedPoints X → ringKrullDim (X.presheaf.stalk x) ≤ d) :
    topologicalKrullDim X ≤ d := by
  rw [topologicalKrullDim, krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx, hc⟩ := nonempty_inter_closedPoints Z.isIrreducible.nonempty
    Z.isClosed.isLocallyClosed
  have hle : (irreducibleSetEquivPoints (α := ↥X)).symm x ≤ Z := by
    change closure ({x} : Set X) ⊆ (Z : Set X)
    exact closure_minimal (Set.singleton_subset_iff.mpr hx) Z.isClosed
  have hd := h x hc
  rw [ringKrullDim_stalk_eq_coheight,
    ← coheight_orderIso (irreducibleSetEquivPoints (α := ↥X)).symm x] at hd
  exact (WithBot.coe_le_coe.mpr (coheight_anti hle)).trans hd

theorem stalkBound {K : Type*} [Field K] (A : Over (Spec (.of K)))
    [LocallyOfFiniteType A.hom] {d : WithBot ℕ∞}
    (h : ∀ x : A.left, x ∈ closedPoints A.left →
      ringKrullDim (A.left.presheaf.stalk x) ≤ d) :
    topologicalKrullDim A.left ≤ d := by
  have : JacobsonSpace ↥A.left := LocallyOfFiniteType.jacobsonSpace A.hom
  exact stalkBoundJacobson A.left h

end Q484.Local

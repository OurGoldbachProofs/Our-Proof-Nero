import Mathlib

open AlgebraicGeometry

namespace Q484.AddChange

theorem ggk_cover {X : Scheme.{0}} [QuasiSeparatedSpace X] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    ∃ (m : ℕ) (r : Fin m → Γ(X, U)), (∀ i, X.basicOpen (r i) ≤ V) ∧
      ∀ x : X, x ∈ U → x ∈ V → ∃ i, x ∈ X.basicOpen (r i) := by
  classical
  have hc : IsCompact ((U : Set X) ∩ (V : Set X)) :=
    QuasiSeparatedSpace.inter_isCompact _ _ U.2 hU.isCompact V.2 hV.isCompact
  let D := {r : Γ(X, U) // X.basicOpen r ≤ V}
  have hcov : (U : Set X) ∩ (V : Set X) ⊆ ⋃ r : D, (X.basicOpen r.val : Set X) := by
    intro x hx
    obtain ⟨r, hr, hxr⟩ := hU.exists_basicOpen_le (V := V) ⟨x, hx.2⟩ hx.1
    exact Set.mem_iUnion.mpr ⟨⟨r, hr⟩, hxr⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover (fun r : D => (X.basicOpen r.val : Set X))
    (fun r => (X.basicOpen r.val).2) hcov
  let e := Fintype.equivFin s
  refine ⟨_, fun i => (e.symm i).val.val, fun i => (e.symm i).val.property, ?_⟩
  intro x hx hy
  obtain ⟨r, hr, hxr⟩ := Set.mem_iUnion₂.mp (hs ⟨hx, hy⟩)
  refine ⟨e ⟨r, hr⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply] using (show x ∈ X.basicOpen r.val from hxr)

end Q484.AddChange

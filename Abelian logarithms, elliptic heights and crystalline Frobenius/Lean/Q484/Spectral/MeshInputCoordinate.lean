import Q484.Spectral.LatticeMeshProjection
import Q484.Spectral.LatticeMesh

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g)
  {S : Type} (snap : ↥(latticeLocations P) → S)

def meshInputSite (_k : Fin (R^3)) (a : J) (j : ↥((P a).sites.erase (c.star a)))
    (y : ↥(freeChecks R (P a).sites j.val)) : S :=
  snap (latticeFreeLocation P a ⟨j.val, (Finset.mem_erase.mp j.property).2⟩ y)

def meshInputRead (k : Fin (R^3)) (a : J) (j : ↥((P a).sites.erase (c.star a)))
    (y : ↥(freeChecks R (P a).sites j.val)) :
    incidenceBasis snap (latticeBoundaryAlphabet P) (meshInputSite c snap k a j y) →
      ZMod (P a).m :=
  fun w => w ⟨latticeFreeLocation P a ⟨j.val, (Finset.mem_erase.mp j.property).2⟩ y, rfl⟩
    a k ⟨j.val, (Finset.mem_erase.mp j.property).2⟩ y.property

theorem meshInputCoordinate (z : ∀ s, incidenceBasis snap (latticeBoundaryAlphabet P) s)
    (k : Fin (R^3)) (a : J) (j : ↥((P a).sites.erase (c.star a)))
    (y : ↥(freeChecks R (P a).sites j.val)) :
    (latticeMeshEquiv c snap z).2 a k j y =
      meshInputRead c snap k a j y (z (meshInputSite c snap k a j y)) :=
  boundarySymbols_at P
    (latticeBoundaryEquivLocations P ((incidenceEquiv snap (latticeBoundaryAlphabet P)).symm z))
    a k ⟨j.val, (Finset.mem_erase.mp j.property).2⟩ y

theorem meshInputSite_val (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (k : Fin (R^3)) (a : J) (j : ↥((P a).sites.erase (c.star a)))
    (y : ↥(freeChecks R (P a).sites j.val)) :
    (meshInputSite c (latticeMeshMap P x origin hR hδ) k a j y).val =
      sweepSnap δ ((R : ℝ)⁻¹ • latticePoint x origin y.val) := rfl

end
end Q484.Spectral

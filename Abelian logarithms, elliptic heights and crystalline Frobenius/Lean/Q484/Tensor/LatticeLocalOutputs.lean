import Q484.Spectral.LatticeLocations

namespace Q484.Tensor
open Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g)

def latticeLocalOutputs :
    latticeOutputs (chamberPorts P c) × latticeInputs (chamberPorts P c) ≃
      ∀ y, latticeBoundaryAlphabet P y :=
  (latticeBoundaryEquiv P c).symm.trans (latticeBoundaryEquivLocations P).symm

variable (x : latticeOutputs (chamberPorts P c)) (z : latticeInputs (chamberPorts P c))
  (y : ↥(latticeLocations P)) (a : J) (k : Fin (R^3))

theorem latticeLocalOutputs_star (hy : y.val ∈ freeChecks R (P a).sites (c.star a)) :
    latticeLocalOutputs c (x,z) y a k ⟨c.star a,c.mem a⟩ hy = x a k ⟨y.val,hy⟩ := by
  change joinBoundary P c x z a k ⟨c.star a,c.mem a⟩ ⟨y.val,hy⟩ = _
  simp [joinBoundary]

theorem latticeLocalOutputs_other (j : ↥((P a).sites.erase (c.star a)))
    (hy : y.val ∈ freeChecks R (P a).sites j.val) :
    latticeLocalOutputs c (x,z) y a k ⟨j.val,(Finset.mem_erase.mp j.property).2⟩ hy =
      z a k j ⟨y.val,hy⟩ := by
  change joinBoundary P c x z a k ⟨j.val,(Finset.mem_erase.mp j.property).2⟩ ⟨y.val,hy⟩ = _
  simp [joinBoundary, (Finset.mem_erase.mp j.property).1]

theorem latticeLocalOutputs_symm_star (b : ∀ y, latticeBoundaryAlphabet P y)
    (t : ↥(freeChecks R (P a).sites (c.star a))) :
    ((latticeLocalOutputs c).symm b).1 a k t =
      b (latticeFreeLocation P a ⟨_,c.mem a⟩ t) a k ⟨_,c.mem a⟩ t.property := by
  exact boundarySymbols_at P (latticeBoundaryEquivLocations P b) a k ⟨_,c.mem a⟩ t

theorem latticeLocalOutputs_symm_other (b : ∀ y, latticeBoundaryAlphabet P y)
    (j : ↥((P a).sites.erase (c.star a))) (t : ↥(freeChecks R (P a).sites j.val)) :
    ((latticeLocalOutputs c).symm b).2 a k j t =
      b (latticeFreeLocation P a ⟨_,(Finset.mem_erase.mp j.property).2⟩ t)
        a k ⟨_,(Finset.mem_erase.mp j.property).2⟩ t.property := by
  exact boundarySymbols_at P (latticeBoundaryEquivLocations P b) a k
    ⟨_,(Finset.mem_erase.mp j.property).2⟩ t

end
end Q484.Tensor

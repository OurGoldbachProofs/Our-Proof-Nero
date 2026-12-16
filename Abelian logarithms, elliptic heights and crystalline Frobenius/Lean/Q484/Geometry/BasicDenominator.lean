import Mathlib

namespace Q484.Geometry
open CategoryTheory AlgebraicGeometry

theorem basicDenominator {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U)
    (h : Γ(X, U)) (t : Γ(X, X.basicOpen h)) :
    ∃ (n : ℕ) (a : Γ(X, U)),
      X.presheaf.map (homOfLE (X.basicOpen_le h)).op a =
        (X.presheaf.map (homOfLE (X.basicOpen_le h)).op h) ^ n * t := by
  have := hU.isLocalization_basicOpen h
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj h t
  exact ⟨n, a, ha.symm.trans (mul_comm _ _)⟩

end Q484.Geometry

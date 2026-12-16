import Mathlib

namespace Q484.Local
open IsLocalRing
open scoped ENat

theorem cotangentDimension (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ringKrullDim R ≤ (Module.finrank (ResidueField R) (CotangentSpace R) : WithBot ℕ∞) := by
  have h := ringKrullDim_le_spanFinrank_maximalIdeal R
  rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace_of_fg
    (Ideal.fg_of_isNoetherianRing (maximalIdeal R))] at h
  exact h

theorem affineCotangentDimension (R : Type*) [CommRing R] [IsNoetherianRing R] (n : ℕ)
    (h : ∀ (m : Ideal R) [m.IsMaximal], Module.finrank
      (ResidueField (Localization.AtPrime m)) (CotangentSpace (Localization.AtPrime m)) ≤ n) :
    ringKrullDim R ≤ (n : WithBot ℕ∞) := by
  rw [ringKrullDim_le_iff_isMaximal_height_le]
  intro m hm
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)]
  refine (cotangentDimension _).trans ?_
  exact_mod_cast h m

end Q484.Local


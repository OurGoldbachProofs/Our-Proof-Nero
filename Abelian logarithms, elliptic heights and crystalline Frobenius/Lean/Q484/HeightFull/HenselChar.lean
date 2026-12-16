import Q484.HeightFull.HenselUnits

namespace Q484.Height
open IsLocalRing

variable {R : Type*} [CommRing R] {p N : ℕ}

theorem residue_prime_to_isUnit [IsLocalRing R] [CharP (ResidueField R) p]
    (h : ¬ p ∣ N) : IsUnit (N : R) := by
  rw [← residue_ne_zero_iff_isUnit,map_natCast]
  exact mt (CharP.cast_eq_zero_iff (ResidueField R) p N).mp h

theorem hensel_unit_root_prime_to [HenselianLocalRing R] [IsSepClosed (ResidueField R)]
    [CharP (ResidueField R) p] (h : ¬ p ∣ N) (u : Rˣ) :
    ∃ v : Rˣ, v ^ N = u :=
  hensel_unit_root (residue_prime_to_isUnit h) u

theorem hensel_root_of_unity_prime_to [HenselianLocalRing R] [IsSepClosed (ResidueField R)]
    [CharP (ResidueField R) p] (h : ¬ p ∣ N)
    {Ω : Type*} [Field Ω] (j : R →+* Ω) (hj : Function.Injective j)
    (ζ : Ω) (hζ : ζ ^ N = 1) : ∃ v : Rˣ, v ^ N = 1 ∧ j v.val = ζ :=
  hensel_root_of_unity (residue_prime_to_isUnit h) j hj ζ hζ

end Q484.Height

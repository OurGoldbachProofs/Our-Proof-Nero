import Mathlib

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal

universe u

theorem trace_away_point (B R k : Type u) [CommRing B] [CommRing R] [Field k]
    [Algebra B R] (i : B →+* k) (v : R →+* k) (hv : ∀ z, v (algebraMap B R z) = i z)
    (d : R) (hd : Spec.map (CommRingCat.ofHom v) (⊥ : PrimeSpectrum k) ∈ PrimeSpectrum.basicOpen d) :
    ∃ g : Localization.Away d →+* k, ∀ z, g (algebraMap B (Localization.Away d) z) = i z := by
  have hn : v d ≠ 0 := by
    intro he
    apply (PrimeSpectrum.mem_basicOpen d _).mp hd
    change v d ∈ (⊥ : Ideal k)
    exact Ideal.mem_bot.mpr he
  have hu := isUnit_iff_ne_zero.mpr hn
  let g : Localization.Away d →+* k := IsLocalization.Away.lift d hu
  refine ⟨g,fun z => ?_⟩
  rw [IsScalarTower.algebraMap_apply B R (Localization.Away d)]
  have h : g (algebraMap R (Localization.Away d) (algebraMap B R z)) = v (algebraMap B R z) := IsLocalization.Away.lift_eq d hu _
  exact h.trans (hv z)

end Q484.Crystal


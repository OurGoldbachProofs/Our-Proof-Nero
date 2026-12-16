import Q473Plus.Lie.PrimitiveTower
import Q473Plus.Lie.WeightCharacter

namespace Q473Plus.Lie
open Matrix

structure LocalIntegers (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra ℚ_[p] L] where
  V : Type
  [ring : CommRing V]
  [domain : IsDomain V]
  [valuation : ValuationRing V]
  [base : Algebra ℤ_[p] V]
  [incl : Algebra V L]
  [frac : IsFractionRing V L]
  compat : ∀ z : ℤ_[p], algebraMap V L (algebraMap ℤ_[p] V z) =
    algebraMap ℚ_[p] L (algebraMap ℤ_[p] ℚ_[p] z)
  basis : Module.Basis (Fin (Module.finrank ℚ_[p] L)) ℤ_[p] V

attribute [instance] LocalIntegers.ring LocalIntegers.domain LocalIntegers.valuation
  LocalIntegers.base

theorem weight_integral {p d : ℕ} [Fact p.Prime] (W : Subgroup (Mat d p)ˣ)
    (x : Fin d → AlgebraicClosure ℚ_[p]) (hx : x ≠ 0)
    (he : ∀ g ∈ W, ∃ z : AlgebraicClosure ℚ_[p], (g : Mat d p).map
      ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x)
    (integers : ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L → Nonempty (LocalIntegers p L)) :
    ∃ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]), FiniteDimensional ℚ_[p] L ∧
      Module.finrank ℚ_[p] L ≤ d ∧ ∃ O : LocalIntegers p L,
        ∃ u : Fin d → O.V, (∃ i, u i = 1) ∧ ∀ g : W, ∃ c : O.V,
          (g.val : Mat d p).map (algebraMap ℤ_[p] O.V) *ᵥ u = c • u := by
  obtain ⟨L,hL,hd,w,hw,hg⟩ := weight_character W x hx he
  obtain ⟨O⟩ := integers L hL
  refine ⟨L,hL,hd,O,?_⟩
  letI : Algebra O.V L := O.incl
  letI : IsFractionRing O.V L := O.frac
  apply Grid.primitive_eigen (fun g : W => (g.val : Mat d p).map (algebraMap ℤ_[p] O.V)) w hw
  intro g
  have eq : ((g.val : Mat d p).map (algebraMap ℤ_[p] O.V)).map (algebraMap O.V L) =
      (g.val : Mat d p).map ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])) := by
    apply Matrix.ext
    intro i j
    exact O.compat ((g.val : Mat d p) i j)
  rw [eq]
  exact hg g

end Q473Plus.Lie

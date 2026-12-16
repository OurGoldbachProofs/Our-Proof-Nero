import Q484.Crystal.FrobRatExtension

namespace Q484.Crystal
open WeierstrassCurve
open scoped nonZeroDivisors Polynomial

variable {k : Type*} [Field k]

theorem weierstrass_rat_finite (W : Affine k) :
    ∃ _inst : Algebra (RatFunc k) W.FunctionField,
      IsScalarTower k[X] (RatFunc k) W.FunctionField ∧
      Module.Finite (RatFunc k) W.FunctionField := by
  have : Module.Finite k[X] W.CoordinateRing :=
    Module.Finite.of_basis (Affine.CoordinateRing.basis W)
  let i := FaithfulSMul.algebraMap_injective k[X] W.FunctionField
  let j : RatFunc k →+* W.FunctionField := IsFractionRing.lift i
  let : Algebra (RatFunc k) W.FunctionField := j.toAlgebra
  have ht : IsScalarTower k[X] (RatFunc k) W.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap i x).symm
  exact ⟨inferInstance, ht, Module.Finite.of_isLocalization k[X] W.CoordinateRing k[X]⁰⟩

theorem frob_weierstrass_finrank (W : Affine k)
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP W.FunctionField p] :
    Module.finrank (frobenius W.FunctionField p).fieldRange W.FunctionField = p := by
  obtain ⟨_, _, _⟩ := weierstrass_rat_finite W
  exact frob_rat_extension_finrank k W.FunctionField p

end Q484.Crystal

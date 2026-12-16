import Q484.HeightFull.IntegralDivision
import Q484.HeightFull.MinimalInertia

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division

variable {K Ω I J : Type} [Field K] [Field Ω] [Algebra K Ω]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

/-- First lift through the abelian quotient, then correct the torus in the
integral model. The integral model need not split as a group extension. -/
theorem integral_orbit_fixed (N : ℕ) (q : fieldRows G Ω)
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (hi : Function.Injective i) (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (τ : Ω ≃ₐ[K] Ω)
    {O D A : Type} [CommRing O] [AddCommGroup D] [AddCommGroup A] (map : O →+* Ω)
    (div : ∀ u : Oˣ, ∃ v : Oˣ, v ^ N = u)
    (roots : ∀ u : Ωˣ, u ^ N = 1 → ∃ v : Oˣ, Units.map map.toMonoidHom v = u)
    (torusO : (J → Additive Oˣ) →+ D) (projO : D →+ (I → A)) (onto : Function.Surjective projO)
    (exactO : ∀ y, projO y = 0 ↔ ∃ z, torusO z = y)
    (j : D →+ fieldRows G Ω) (k : A →+ fieldRows B Ω) (hk : Function.Injective k)
    (comm : ∀ y a, p (j y) a = k (projO y a))
    (toric : ∀ z, j (torusO z) = i (fun s => Additive.ofMul (Units.map map.toMonoidHom (z s).toMul)))
    (R : D) (integral : N • q = j R)
    (abel : ∀ a : A, ∀ y, N • y = k a → ∃ b, k b = y)
    (fixG : ∀ z, τ • j z = j z) (fixB : ∀ z, τ • k z = k z) :
    (∀ y : fieldRows G Ω, N • y = N • q → τ • y = y) ∧
    (∀ y : fieldRows B Ω, N • y = 0 → τ • y = y) := by
  let K₀ : (I → A) →+ (I → fieldRows B Ω) :=
    { toFun := fun y a => k (y a)
      map_zero' := funext fun _ => map_zero k
      map_add' := fun y z => funext fun _ => map_add k _ _ }
  have inj : Function.Injective K₀ := fun _ _ h => funext fun a => hk (congrFun h a)
  have base (y : I → fieldRows B Ω) (hy : N • y = K₀ (projO R)) : ∃ b, K₀ b = y := by
    choose b hb using fun a => abel (projO R a) (y a) (congrFun hy a)
    exact ⟨b,funext hb⟩
  constructor
  · intro y hy
    obtain ⟨z,rfl⟩ := integral_division_fibre N i p hi hex torusO projO onto exactO
      (integral_torus_division J N div) j K₀ inj (fun y => funext (comm y))
      (integral_torus_torsion N map roots i torusO j toric) R base y (hy.trans integral)
    exact fixG z
  · intro y hy
    obtain ⟨z,rfl⟩ := abel 0 y (hy.trans (map_zero k).symm)
    exact fixB z

end Q484.Height

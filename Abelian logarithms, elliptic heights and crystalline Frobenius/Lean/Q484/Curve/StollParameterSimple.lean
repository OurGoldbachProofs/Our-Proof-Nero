import Q484.Curve.StollImmersionSimple
import Q484.Curve.StollParameterTangent

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Rank Q484.Spread Module
open scoped Classical CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra schemePointZariski pointZariski sectionAlgebra
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] {n : ℕ} (C : Over (Spec (.of k)))
local notation "Pts" => (fieldSource k ⟶ C)

variable [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [IsIntegral C.left] [IsProper C.hom]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K] [IsAlgClosed K]
theorem stollParameterSimple (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety k) (f : C ⟶ A.variety) [IsClosedImmersion f.left]
    (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    (G : Submodule k (PowerSeries k)) [FiniteDimensional k G] (dim : finrank k G = n)
    (jet : Pts → G →ₗ[k] PowerSeries k)

    (ha : IsAffineOpen chart.U)
    (gen : Dense (AddSubgroup.closure (Set.range fun z : Pts × Pts =>
      (Additive.ofMul (z.1 ≫ f) : A.points) - Additive.ofMul (z.2 ≫ f)) : Set A.points))
    {M : Type} [Field M] [Algebra k M] (U : C.left.Opens) [Nonempty U] [IsDomain Γ(C.left,U)]
    [Algebra Γ(C.left,U) M] [IsFractionRing Γ(C.left,U) M] [IsScalarTower k Γ(C.left,U) M]
    (t : Γ(C.left,U)) (δ : Derivation k M M) (hu : δ (algebraMap Γ(C.left,U) M t) = 1)
    (φ : Module.Dual k (Fin n → k) →ₗ[k] G)
    (expand : ∀ x : Pts, Lie.localRing C x →ₐ[k] PowerSeries k)
    (π : ∀ x : Pts, Lie.localRing C x) (param : ∀ x, expand x (π x) = PowerSeries.X)
    (first : ∀ x, invariantTangent ((lieParameterEquiv A chart good).symm
        (fun j => PowerSeries.coeff 0 (jet x (φ (LinearMap.proj j))))) =
      (invariantTangent (stollParameterTangent C x (expand x) (stollExpansionResidue C x (expand x))) ≫ f) / (invariantTangent (0 : lieSpace C x) ≫ f))
    (generic : G →ₗ[k] Module.Dual M (Derivation k M M))
    (hdiff : IsMapDifferential C U t A chart f (generic.comp φ))
    : Function.Bijective φ ∧
    (stollFixed A Γ L = ⊥ →
      ∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
        [CompleteSpace T] [IsAlgClosed T] [Algebra k T] [NormedAlgebra ℚ_[q] T],
        Dense {z : T | IsAlgebraic ℚ_[q] z} →
        ∀ N : A.points →+ (Fin n → T), A.normalizedLog q chart N →
        commonZeros Γ (stollCurvePoints C A f) L K = commonZeros Γ (stollCurvePoints C A f) N T ∧
        ∀ x ∈ commonZeros Γ (stollCurvePoints C A f) N T,
          ExactSeriesOrder (annihilatorIdeal (Submodule.span T (N '' (Γ : Set A.points)))
            (fun i j => algebraMap k T (stollFormalPrimitive φ (jet x) i j))) 1) := by
  exact stollImmersionSimple C main A f chart good Γ p hd L hn G dim jet ha gen U t δ hu φ
    (fun x => stollParameterTangent C x (expand x) (stollExpansionResidue C x (expand x)))
    (fun x => stollParameterTangent_ne C x (expand x) (stollExpansionResidue C x (expand x))
      (π x) (param x)) first generic hdiff

end Q484.Curve

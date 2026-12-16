import Q484.Curve.StollJacobianSimple
import Q484.Curve.DifferentialRing

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Rank Q484.Spread Module
open scoped Classical CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski sectionAlgebra
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] {n : ℕ} (C : Over (Spec (.of k)))
local notation "Pts" => (fieldSource k ⟶ C)

theorem stollImmersionFree (A : AbelianVariety k) (f : C ⟶ A.variety) [Mono f.left]
    (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    {G : Submodule k (PowerSeries k)} (jet : Pts → G →ₗ[k] PowerSeries k)
    (φ : Module.Dual k (Fin n → k) →ₗ[k] G)
    (v : ∀ x : Pts, lieSpace C x) (hv : ∀ x, v x ≠ 0)
    (first : ∀ x, invariantTangent ((lieParameterEquiv A chart good).symm
        (fun j => PowerSeries.coeff 0 (jet x (φ (LinearMap.proj j))))) =
      (invariantTangent (v x) ≫ f) / (invariantTangent (0 : lieSpace C x) ≫ f)) :
    ∀ x, ∃ w : G, PowerSeries.coeff 0 (jet x w) ≠ 0 := by
  intro x
  by_contra! h
  have hz : (fun j => PowerSeries.coeff 0 (jet x (φ (LinearMap.proj j)))) = 0 :=
    funext fun j => h _
  have eq := first x
  rw [hz,map_zero,show invariantTangent (0 : lieSpace A.variety A.origin) = 1 from
    Over.OverMorphism.ext (tangentPoint_zero_vector A)] at eq
  apply hv x
  apply tangentPoint_injective
  apply (cancel_mono f.left).mp
  exact congrArg (fun z : dualFieldSource k ⟶ A.variety => z.left) (div_eq_one.mp eq.symm)

variable [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [IsIntegral C.left] [IsProper C.hom]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K] [IsAlgClosed K]
theorem stollImmersionSimple (main : allPlacesAbelianLogarithm)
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
    (v : ∀ x : Pts, lieSpace C x) (hv : ∀ x, v x ≠ 0)
    (first : ∀ x, invariantTangent ((lieParameterEquiv A chart good).symm
        (fun j => PowerSeries.coeff 0 (jet x (φ (LinearMap.proj j))))) =
      (invariantTangent (v x) ≫ f) / (invariantTangent (0 : lieSpace C x) ≫ f))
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
  exact stollJacobianSimple C main A f chart good Γ p hd L hn G dim jet
    (stollImmersionFree C A f chart good jet φ v hv first) ha gen U t δ hu φ generic hdiff

end Q484.Curve

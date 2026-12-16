import Q484.Curve.StollDualPullRegular
import Q484.Curve.StollDiagonalOrders
import Q484.Curve.StollAffineDerivation
import Q484.Curve.StollStalkFiniteType
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module MvPolynomial
open scoped Classical CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K] [IsAlgClosed K]
    {n : ℕ} (C : Over (Spec (.of k))) [IsIntegral C.left] [IsProper C.hom]
local notation "Pts" => (fieldSource k ⟶ C)

attribute [local instance] schemePointZariski pointZariski sectionAlgebra
theorem stoll_differential_orders (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety k) (f : C ⟶ A.variety) (hxC : topologicalKrullDim C.left ≤ 1)
    (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    (rank : finrank K (Submodule.span K (L '' (Γ : Set A.points))) < n)
    (positive : 0 < topologicalKrullDim C.left) [Algebra k C.left.functionField]
    [∀ x : Pts, IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField]
    (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (expand : ∀ x : Pts, stollStalk C x →ₐ[k] PowerSeries k) (param : ∀ x, expand x (π x) = PowerSeries.X)
    (hk : Algebra.trdeg k C.left.functionField ≤ 1)
    (ha : IsAffineOpen chart.U)
    (gen : Dense (AddSubgroup.closure (Set.range fun z : Pts × Pts =>
      (Additive.ofMul (z.1 ≫ f) : A.points) - Additive.ofMul (z.2 ≫ f)) : Set A.points))
    (U : C.left.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (t : Γ(C.left,U)) (δ : Derivation k C.left.functionField C.left.functionField)
    (hu : δ (C.left.germToFunctionField U t) = 1)
    (z : Fin n → C.left.functionField)
    (hdiff : letI : Algebra Γ(C.left,U) C.left.functionField := (C.left.germToFunctionField U).hom.toAlgebra
      IsMapDifferential C U t A chart f (diagonalForms (F := k) (C.left.germToFunctionField U t) z))
    (rr : ∀ (a : Pts → C.left.functionFieldˣ) (R : Pts →₀ ℤ),
      (∀ x, (a x).val = (δ (algebraMap (stollStalk C x) C.left.functionField (π x)))⁻¹) →
      (∀ x, stollPrincipal C hxC π irr (a x) x = R x) →
      ∀ d, (finrank k (stollSections C π irr d) : ℤ) - finrank k (stollSections C π irr (R-d)) =
        stollDegree d + 1 - finrank k (stollSections C π irr R)) :
    ∃ (a : Pts → C.left.functionFieldˣ) (R : Pts →₀ ℤ),
    (∀ x, (a x).val = (δ (algebraMap (stollStalk C x) C.left.functionField (π x)))⁻¹) ∧
    (∀ x, stollPrincipal C hxC π irr (a x) x = R x) ∧
    ∃ hz : ∀ i, z i ∈ stollSections C π irr R,
    let φ := stollDiagonalPull (stollSections C π irr R) z hz
    ∃ germ : ∀ x : Pts, (stollSections C π irr R) →ₗ[k] stollStalk C x,
    (∀ x w, algebraMap (stollStalk C x) C.left.functionField (germ x w) = (a x).val * w.val) ∧
    let c := fun x => stollSectionPrimitive φ ((expand x).toLinearMap.comp (germ x))
    ∃ D : Pts → ℕ, {x | D x ≠ 0}.Finite ∧
      (∀ x, (∀ l, π x ^ D x ∣ germ x (stollQuotientPull (stollFixed A Γ L) φ l)) ∧
        ∃ l, ¬ π x ^ (D x + 1) ∣ germ x (stollQuotientPull (stollFixed A Γ L) φ l)) ∧
      (∑' x : commonZeros Γ (stollCurvePoints C A f) L K, D x.val) ≤
        2 * finrank k (stollSections C π irr R) - 2 * (n - finrank k (stollFixed A Γ L)) ∧
      ∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
        [CompleteSpace T] [IsAlgClosed T] [Algebra k T] [NormedAlgebra ℚ_[q] T],
        Dense {z : T | IsAlgebraic ℚ_[q] z} →
        ∀ N : A.points →+ (Fin n → T), A.normalizedLog q chart N →
        commonZeros Γ (stollCurvePoints C A f) L K = commonZeros Γ (stollCurvePoints C A f) N T ∧
        (∀ x ∈ commonZeros Γ (stollCurvePoints C A f) N T,
          ExactSeriesOrder (annihilatorIdeal (Submodule.span T (N '' (Γ : Set A.points)))
            (fun i j => algebraMap k T (c x i j))) (D x + 1)) ∧
        (finrank k (stollSections C π irr R) = n → stollFixed A Γ L = ⊥ → ∀ x ∈ commonZeros Γ (stollCurvePoints C A f) N T,
          ExactSeriesOrder (annihilatorIdeal (Submodule.span T (N '' (Γ : Set A.points)))
            (fun i j => algebraMap k T (c x i j))) 1) := by
  letI : ∀ x : Pts, Algebra.EssFiniteType k (stollStalk C x) := stollStalkFiniteType C
  obtain ⟨a,R,D,ha',ord,_,eq,_⟩ := stollAffineDifferentialDivisor C hxC hk π irr expand param δ
    (C.left.germToFunctionField U t) hu
  obtain ⟨x,hx⟩ := stoll_open_point C (U := U)
    (show (U : Set C.left).Nonempty from ⟨_,(Classical.choice (inferInstance : Nonempty U)).property⟩)
  letI : Algebra Γ(C.left,U) C.left.functionField := (C.left.germToFunctionField U).hom.toAlgebra
  letI : IsDomain Γ(C.left,U) := Function.Injective.isDomain
    (C.left.germToFunctionField U).hom (C.left.germToFunctionField_injective U)
  letI : IsFractionRing Γ(C.left,U) C.left.functionField := stollAffineFraction C.left U hU
  letI : IsScalarTower k Γ(C.left,U) C.left.functionField := stollAffineTower C U x hx
  have hz := stollDualPullRegular C hxC π irr R a ord D δ eq A chart f U (fun s => rfl) t hu z hdiff
  refine ⟨a,R,ha',ord,hz,?_⟩
  exact stoll_diagonal_orders C main A f hxC chart good Γ p hd L hn rank positive π irr
    expand param R (rr a R ha' ord) a ord ha gen U t δ hu z hz hdiff

end Q484.Curve

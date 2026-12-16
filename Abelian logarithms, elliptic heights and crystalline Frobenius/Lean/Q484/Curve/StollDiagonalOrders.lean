import Q484.Curve.StollDivisorOrders
import Q484.Curve.StollDiagonalSections
import Q484.Curve.StollRRFinite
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
theorem stoll_diagonal_orders (main : allPlacesAbelianLogarithm)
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
    (R : Pts →₀ ℤ)
    (rr : ∀ d, (finrank k (stollSections C π irr d) : ℤ) -
      finrank k (stollSections C π irr (R-d)) =
      stollDegree d + 1 - finrank k (stollSections C π irr R))
    (a : Pts → C.left.functionFieldˣ)
    (ord : ∀ x, stollPrincipal C hxC π irr (a x) x = R x)
    (ha : IsAffineOpen chart.U)
    (gen : Dense (AddSubgroup.closure (Set.range fun z : Pts × Pts =>
      (Additive.ofMul (z.1 ≫ f) : A.points) - Additive.ofMul (z.2 ≫ f)) : Set A.points))
    (U : C.left.Opens) [Nonempty U] [IsDomain Γ(C.left,U)]
    [Algebra Γ(C.left,U) C.left.functionField] [IsFractionRing Γ(C.left,U) C.left.functionField] [IsScalarTower k Γ(C.left,U) C.left.functionField]
    (t : Γ(C.left,U)) (δ : Derivation k C.left.functionField C.left.functionField) (hu : δ (algebraMap Γ(C.left,U) C.left.functionField t) = 1)
    (z : Fin n → C.left.functionField) (hz : ∀ i, z i ∈ stollSections C π irr R)
    (hdiff : IsMapDifferential C U t A chart f
      (diagonalForms (F := k) (algebraMap Γ(C.left,U) C.left.functionField t) z))
    : let φ := stollDiagonalPull (stollSections C π irr R) z hz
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
  have weak : ∃ b : ℤ, ∀ d, stollDegree d + 1 - b ≤
      (finrank k (stollSections C π irr d) : ℤ) := by
    refine ⟨finrank k (stollSections C π irr R),fun d => ?_⟩
    have h := rr d
    omega
  letI := stollInfinitePoints C positive
  letI := stollRRFinite C π irr weak (Classical.choice (inferInstance : Nonempty Pts))
  exact stoll_divisor_orders C main A f hxC chart good Γ p hd L hn rank positive π irr
    expand param R rr a ord ha gen (M := C.left.functionField) U t δ hu
    (stollDiagonalPull (stollSections C π irr R) z hz)
    (stollGenericSection (stollSections C π irr R) (algebraMap Γ(C.left,U) C.left.functionField t))
    (by rw [stollGenericSection_comp]; exact hdiff)

end Q484.Curve

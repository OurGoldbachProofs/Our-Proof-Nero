import Q484.Curve.StollDiagonalOrders
import Q484.Curve.StollPrimitiveIdentity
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
theorem stoll_taylor_orders (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety k) (f : C ⟶ A.variety) (hxC : topologicalKrullDim C.left ≤ 1)
    (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    [FiniteDimensional ℚ (TensorProduct ℤ ℚ Γ)] (rank : finrank ℚ (TensorProduct ℤ ℚ Γ) < n)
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
    (z : Fin n → C.left.functionField) (u : ∀ x : Pts, Fin n → stollStalk C x)
    (hu' : ∀ x j, algebraMap (stollStalk C x) C.left.functionField (u x j) = (a x).val * z j)
    (c : Pts → ℕ → Fin n → k) (hc : ∀ x, c x 0 = 0)
    (deriv : ∀ x i j, PowerSeries.coeff i (expand x (u x j)) = differentialCoeffs (c x) i j)
    (hdiff : IsMapDifferential C U t A chart f
      (diagonalForms (F := k) (algebraMap Γ(C.left,U) C.left.functionField t) z))
    : ∃ D : Pts → ℕ, {x | D x ≠ 0}.Finite ∧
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
  have hz (i : Fin n) := stollRegularDiagonal C hxC π irr R a ord (z i)
    (fun x => ⟨u x i,hu' x i⟩)
  obtain ⟨germ,rel,D,finite,_,bound,orders⟩ := stoll_diagonal_orders C main A f hxC chart good Γ p
    hd L hn ((stoll_log_rank_bound Γ L).trans_lt rank) positive π irr expand param R rr a ord ha gen U t δ hu z hz hdiff
  have identity : (fun x => stollSectionPrimitive (stollDiagonalPull (stollSections C π irr R) z hz)
      ((expand x).toLinearMap.comp (germ x))) = c := by
    funext x
    exact stollPrimitiveIdentity C π irr R a germ rel z hz x (u x) (hu' x) (expand x) (c x) (hc x) (deriv x)
  refine ⟨D,finite,bound,?_⟩
  rw [← identity]
  exact orders

end Q484.Curve

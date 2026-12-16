import Q484.Curve.StollSmoothOrders
import Q484.Curve.StollPointArc
import Q484.Curve.StollArcLogTaylor
import Q484.Curve.CpBasisLog
import Q484.Curve.StollBasisAffine
import Q484.Rank.ComplexPadic
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module MvPolynomial
open scoped Classical CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K] [IsAlgClosed K]
    {n : ℕ} (C : Over (Spec (.of k))) [IsIntegral C.left] [IsProper C.hom] [Smooth C.hom]
local notation "Pts" => (fieldSource k ⟶ C)

attribute [local instance] VectorExtension.ambientTopology schemePointZariski pointZariski sectionAlgebra
open Filter Topology
theorem stoll_basis_orders [Countable k] (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety k) (f : C ⟶ A.variety) (hd : topologicalKrullDim C.left = 1)
    (basis : Basis (Fin n) k (lieSpace A.variety A.origin))
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [Algebra k (PadicComplex p)]
    (rank : finrank (PadicComplex p) (Submodule.span (PadicComplex p) (A.basisLog basis p (PadicComplex p) '' (Γ : Set A.points))) < n)
    (gen : Dense (AddSubgroup.closure (Set.range fun z : Pts × Pts =>
      (Additive.ofMul (z.1 ≫ f) : A.points) - Additive.ofMul (z.2 ≫ f)) : Set A.points))
    (rr :
    letI := stollFieldAlgebra C
    letI : ∀ x : Pts, IsDiscreteValuationRing (stollStalk C x) := stollSmoothDVR C hd
    letI : ∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField := stollFieldTower C
    ∀ (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x)) (δ : Derivation k C.left.functionField C.left.functionField), δ ≠ 0 →
      ∀ (a : Pts → C.left.functionFieldˣ) (R : Pts →₀ ℤ),
      (∀ x, (a x).val = (δ (algebraMap (stollStalk C x) C.left.functionField (π x)))⁻¹) →
      (∀ x, stollPrincipal C hd.le π irr (a x) x = R x) →
      ∀ d, (finrank k (stollSections C π irr d) : ℤ) - finrank k (stollSections C π irr (R-d)) =
        stollDegree d + 1 - finrank k (stollSections C π irr R)) :
    letI := stollFieldAlgebra C
    letI : ∀ x : Pts, IsDiscreteValuationRing (stollStalk C x) := stollSmoothDVR C hd
    letI : ∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField := stollFieldTower C
    let L := A.basisLog basis p (PadicComplex p)
    ∃ (chart : A.parameters (Fin n)), A.goodParameters chart ∧
    (∀ v i, Lie.eval A.variety A.origin v (chart.germ i) = basis.repr v i) ∧
    ∃ (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x)),
    ∃ (U : C.left.Opens) (_ : Nonempty U) (_ : IsAffineOpen U) (t : Γ(C.left,U))
      (δ : Derivation k C.left.functionField C.left.functionField) (z : Fin n → C.left.functionField),
    (δ (C.left.germToFunctionField U t) = 1) ∧
    (letI : Algebra Γ(C.left,U) C.left.functionField := (C.left.germToFunctionField U).hom.toAlgebra
     IsMapDifferential C U t A chart f (diagonalForms (F := k) (C.left.germToFunctionField U t) z)) ∧
    ∃ expand : ∀ x : Pts, stollStalk C x →ₐ[k] PowerSeries k, (∀ x, expand x (π x) = PowerSeries.X) ∧
    ∃ (a : Pts → C.left.functionFieldˣ) (R : Pts →₀ ℤ),
    (∀ x, (a x).val = (δ (algebraMap (stollStalk C x) C.left.functionField (π x)))⁻¹) ∧
    (∀ x, stollPrincipal C hd.le π irr (a x) x = R x) ∧
    ∃ hz : ∀ i, z i ∈ stollSections C π irr R,
    let φ := stollDiagonalPull (stollSections C π irr R) z hz
    ∃ germ : ∀ x : Pts, (stollSections C π irr R) →ₗ[k] stollStalk C x,
    (∀ x w, algebraMap (stollStalk C x) C.left.functionField (germ x w) = (a x).val * w.val) ∧
    ∃ D : Pts → ℕ, {x | D x ≠ 0}.Finite ∧
      (∀ x, (∀ l, π x ^ D x ∣ germ x (stollQuotientPull (stollFixed A Γ L) φ l)) ∧
        ∃ l, ¬ π x ^ (D x + 1) ∣ germ x (stollQuotientPull (stollFixed A Γ L) φ l)) ∧
      (∑' x : commonZeros Γ (stollCurvePoints C A f) L (PadicComplex p), D x.val) ≤
        2 * finrank k (stollSections C π irr R) - 2 * (n - finrank k (stollFixed A Γ L)) ∧
      ∀ (q : ℕ) [Fact q.Prime] [Algebra k (PadicComplex q)],
      let H := cpBasisLog A basis q
      let N := A.basisLog basis q (PadicComplex q)
      commonZeros Γ (stollCurvePoints C A f) L (PadicComplex p) =
        commonZeros Γ (stollCurvePoints C A f) N (PadicComplex q) ∧
      ∀ x ∈ commonZeros Γ (stollCurvePoints C A f) N (PadicComplex q),
      ∃ (B : C.left.Opens) (_ : IsAffineOpen B) (hx : pointSupport C x ∈ B)
        (y : PadicComplex q → (Over.mk (fieldSpecMap k (PadicComplex q)) ⟶ C))
        (hy : ∀ w, (y w).left (⊥ : PrimeSpectrum (PadicComplex q)) ∈ B),
        y 0 = fieldPointArrow k (PadicComplex q) ≫ x ∧
        (∀ a, AnalyticAt (PadicComplex q) (fun w => sectionValue B a (y w).left (hy w)) 0) ∧
        ∃ b : Γ(C.left,B), ((fun w => sectionValue B b (y w).left (hy w)) =ᶠ[𝓝 0] fun w => w) ∧
        C.left.presheaf.germ B (pointSupport C x) hx b = π x ∧
        let v : PadicComplex q → A.trivialExtension.ambientPoints (PadicComplex q) :=
          fun w => Additive.ofMul (y w ≫ f)
        let g := fun w => H (v w - v 0)
        AnalyticAt (PadicComplex q) g 0 ∧
        ExactSeriesOrder (annihilatorIdeal (Submodule.span (PadicComplex q) (N '' (Γ : Set A.points)))
          (localIntegralTaylor g)) (D x + 1) ∧
        (finrank k (stollSections C π irr R) = n → stollFixed A Γ L = ⊥ →
          ExactSeriesOrder (annihilatorIdeal (Submodule.span (PadicComplex q) (N '' (Γ : Set A.points)))
            (localIntegralTaylor g)) 1) := by
  letI := stollFieldAlgebra C
  letI : ∀ x : Pts, IsDiscreteValuationRing (stollStalk C x) := stollSmoothDVR C hd
  letI : ∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField := stollFieldTower C
  let L := A.basisLog basis p (PadicComplex p)
  obtain ⟨chart,good,hchart,ha⟩ := stollBasisAffine A basis
  have hn : A.normalizedLog p chart L := A.basisLog_normalized basis p (PadicComplex p) chart good hchart
  obtain ⟨π,irr,U,hne,hU,t,δ,z,ht,hP,expand,param,a,R,ha',div,hz,germ,rel,D,fin,ord,bound,all⟩ :=
    stoll_smooth_orders C main A f hd chart good Γ p (complexPadic_dense p) L hn rank ha gen rr
  refine ⟨chart,good,hchart,π,irr,U,hne,hU,t,δ,z,ht,hP,expand,param,a,R,ha',div,hz,germ,rel,D,fin,ord,bound,?_⟩
  intro q hq alg H N
  have hℓ : AmbientLogGerm A.trivialExtension chart H :=
    (cpBasisLog_spec A basis q).2.2 chart good hchart
  have hN' : A.normalizedLog q chart N := A.basisLog_normalized basis q (PadicComplex q) chart good hchart
  obtain ⟨same,exactOrder,simple⟩ := all q (PadicComplex q) (complexPadic_dense q) N hN'
  refine ⟨same,?_⟩
  intro x hx0
  obtain ⟨B,hB,hx,y,hy,h0,analytic,b,hb,hbπ⟩ := stollPointArc (PadicComplex q) C x (π x) (irr x)
  refine ⟨B,hB,hx,y,hy,h0,analytic,b,hb,hbπ,?_⟩
  intro v g
  obtain ⟨hg,eq⟩ := stollArcLogTaylor C hd.le x (π x) (irr x) A chart good f U t δ ht z hP
    (stollSections C π irr R) hz (germ x) (fun w => by rw [rel,ha']) (expand x) (param x)
    B hB hx y hy h0 analytic b hb hbπ H hℓ
  refine ⟨hg,?_⟩
  change localIntegralTaylor g = _ at eq
  rw [eq]
  exact ⟨exactOrder x hx0,fun h h' => simple h h' x hx0⟩

end Q484.Curve

import Q484.Curve.StollBasisOrders
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module MvPolynomial
open scoped Classical CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {n : ℕ} (C : Over (Spec (.of k))) [IsIntegral C.left] [IsProper C.hom] [Smooth C.hom]
local notation "Pts" => (fieldSource k ⟶ C)

attribute [local instance] VectorExtension.ambientTopology schemePointZariski pointZariski sectionAlgebra
open Filter Topology
theorem stoll_basis_simple [Countable k] (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety k) (f : C ⟶ A.variety) (hd : topologicalKrullDim C.left = 1)
    (basis : Basis (Fin n) k (lieSpace A.variety A.origin))
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [Algebra k (PadicComplex p)]
    [FiniteDimensional ℚ (TensorProduct ℤ ℚ Γ)] (rank : finrank ℚ (TensorProduct ℤ ℚ Γ) < n)
    (gen : Dense (AddSubgroup.closure (Set.range fun z : Pts × Pts =>
      (Additive.ofMul (z.1 ≫ f) : A.points) - Additive.ofMul (z.2 ≫ f)) : Set A.points))
    (genus :
    letI := stollFieldAlgebra C
    letI : ∀ x : Pts, IsDiscreteValuationRing (stollStalk C x) := stollSmoothDVR C hd
    letI : ∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField := stollFieldTower C
    ∀ (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x)) (δ : Derivation k C.left.functionField C.left.functionField), δ ≠ 0 →
      ∀ (a : Pts → C.left.functionFieldˣ) (R : Pts →₀ ℤ),
      (∀ x, (a x).val = (δ (algebraMap (stollStalk C x) C.left.functionField (π x)))⁻¹) →
      (∀ x, stollPrincipal C hd.le π irr (a x) x = R x) →
      finrank k (stollSections C π irr R) = n)
    (bot : stollFixed A Γ (A.basisLog basis p (PadicComplex p)) = ⊥)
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
        Irreducible (C.left.presheaf.germ B (pointSupport C x) hx b) ∧
        let v : PadicComplex q → A.trivialExtension.ambientPoints (PadicComplex q) :=
          fun w => Additive.ofMul (y w ≫ f)
        let g := fun w => H (v w - v 0)
        AnalyticAt (PadicComplex q) g 0 ∧
        ExactSeriesOrder (annihilatorIdeal (Submodule.span (PadicComplex q) (N '' (Γ : Set A.points)))
          (localIntegralTaylor g)) 1 := by
  letI := stollFieldAlgebra C
  letI : ∀ x : Pts, IsDiscreteValuationRing (stollStalk C x) := stollSmoothDVR C hd
  letI : ∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField := stollFieldTower C
  obtain ⟨chart,good,hchart,π,irr,U,hne,hU,t,δ,z,ht,hP,expand,param,a,R,ha',div,hz,germ,rel,D,fin,ord,bound,all⟩ :=
    stoll_basis_orders C main A f hd basis Γ p ((stoll_log_rank_bound Γ (A.basisLog basis p (PadicComplex p))).trans_lt rank) gen rr
  have hδ : δ ≠ 0 := by
    intro h
    rw [h] at ht
    exact zero_ne_one ht
  have hgenus := genus π irr δ hδ a R ha' div
  refine fun q hq alg => ?_
  obtain ⟨same,orders⟩ := all q
  refine ⟨same,?_⟩
  intro x hx0
  obtain ⟨B,hB,hx,y,hy,h0,analytic,b,hb,hbπ,hg,_,simple⟩ := orders x hx0
  exact ⟨B,hB,hx,y,hy,h0,analytic,b,hb,hbπ.symm ▸ irr x,hg,simple hgenus bot⟩

end Q484.Curve

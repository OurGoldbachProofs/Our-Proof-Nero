import Q484.Curve.TraceEquivariantExistence
import Q484.Curve.TraceScalarPackage
import Q484.Curve.SchemeTraceDifference
import Q484.Curve.TraceBasisCp
import Q484.Curve.TraceBasisCounterexample
import Q484.Curve.EllipticCoordinates
import Q484.Curve.EllipticDimension
namespace Q484.Curve
open Module Q484.Spread Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)
local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve DescentCompletion)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

variable [DecidableEq DescentField] [DecidableEq Ω] [DecidableEq DescentCompletion]
  [DecidableEq ℚ_[2]]
  (W E : AbelianVariety ℚ) (f : W.variety ⟶ E.variety) [IsMonHom f]
  (c : EllipticCoordinates E)
  (p : Fin 5 → (ambientBase W.variety Ω ⟶ ambientBase E.variety Ω))
  [∀ j, IsMonHom (p j)]
  (hp : IsLimit (Fan.mk (f := fun _ : Fin 5 => ambientBase E.variety Ω)
    (ambientBase W.variety Ω) p))
  (hf : (Over.pullback (fieldSpecMap ℚ Ω)).map f = ∏ j, p j)

local notation "E₀" => ambientBase E.variety Ω
local notation "coordE" => (AddEquiv.trans (AddEquiv.symm (extendedPoints E)) (c.t Ω))

/- §12, saturation-counterexample. External inputs, by source:
   • The usual smooth projective elliptic model of y² = x³ − x with its natural
     field points, dimension one and the order-four action (E, c, hE, hi).
   • The conjugate product presentation and descended trace (W, f, p, hp, hf, perm),
     Milne AG16, Cor. 16.25 and Prop. 16.26, and Weil restriction over schemes
     as in BLR §7.6 Thm. 4. The variable p here indexes projections, not primes.
   • Mordell–Weil over the quintic and over ℚ; Milne, Abelian varieties, §§8, 12
     for multiplication, finite generation of Hom, and the projection obtained
     from complete reducibility after clearing denominators.
   • Milne, Elliptic curves (2006), III.3.17 and 3.18(a), for the geometric
     CM rank bound and the order-four map on this elliptic model.
   The existence of the input models and the geometric comparison maps remains
   external. The kernel, four projections, rank and actual basis logarithms are
   constructed from these inputs. -/
include hp hf in
set_option maxHeartbeats 3500000 in
theorem trace_natural_counterexample [Module.Finite ℤ G] [Module.Finite ℤ B]
    (perm : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (j : Fin 5),
      baseGaloisMap W Ω σ ≫ (p (absoluteFive σ j)).left = (p j).left ≫ baseGaloisMap E Ω σ)
    (hE : finrank Ω (lieSpace (powerBaseObject E).variety (powerBaseObject E).origin) = 1)
    [Module.Finite ℤ ↥(geometricEllipticEnd E (c.t Ω))]
    (hd : finrank ℤ ↥(geometricEllipticEnd E (c.t Ω)) ≤ 2)
    (hi : ellipticCM algebraicI algebraicI_sq ∈ geometricEllipticEnd E (c.t Ω))
    (milneE : (powerBaseObject E).MilneFiniteFlat)
    (milne : ∀ A : AbelianVariety ℚ, A.MilneFiniteFlat)
    (projection : ∀ A : AbelianVariety ℚ,
      letI := baseTopology A Ω
      ∀ H : AddSubgroup (A.pointsOver Ω),
        IsClosed (H : Set (A.pointsOver Ω)) → IsConnected (H : Set (A.pointsOver Ω)) →
        (∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ y ∈ H, σ • y ∈ H) → H ≠ ⊥ → H ≠ ⊤ →
        ∃ (n : ℕ) (u : endRing A Ω), 0 < n ∧
          (∀ x, u.val x ∈ H) ∧ ∀ x ∈ H, u.val x = n • x) :
    ∃ (A : AbelianVariety ℚ) (e : A.pointsOver Ω ≃+ geometricTrace GeoPoints),
      A.variety = schemeKernel f ∧
      (∃ π : Fin 4 → (ambientBase A.variety Ω ⟶ E₀), (∀ i, IsMonHom (π i)) ∧
        Nonempty (IsLimit (Fan.mk (f := fun _ : Fin 4 => E₀) (ambientBase A.variety Ω) π)) ∧
        ∀ i (x : schemePoints (ambientBase A.variety Ω) (fieldSource Ω)),
          coordE (Additive.ofMul (x.toMul ≫ π i)) =
            (e ((extendedPoints A).symm x)).val (Fin.succ i)) ∧
      (∀ (σ : Ω ≃ₐ[ℚ] Ω) (x : A.pointsOver Ω) (j : Fin 5),
        descentPointMap σ.toRingEquiv.toRingHom ((e x).val j) =
          (e (σ • x)).val (absoluteFive σ j)) ∧
      Nonempty (A.points ≃+ arithmeticTraceKernel (X := G) (Y := B) globalPointTrace) ∧
      finrank ℤ G = finrank ℤ B + 2 ∧
      Function.Bijective (algebraMap ℚ (rationalEnds A Ω)) ∧
      simpleOnGeometricSubgroups A Ω ∧
      finrank ℚ (lieSpace A.variety A.origin) = 4 ∧ finrank ℤ A.points = 2 ∧
      Nonempty (Basis (Fin 4) Ω (lieSpace (powerBaseObject A).variety (powerBaseObject A).origin)) ∧
      ∀ (b : Basis (Fin 4) Ω (lieSpace (powerBaseObject A).variety (powerBaseObject A).origin))
        (q : ℕ) [Fact q.Prime] (emb : Ω →+* PadicComplex q),
        divisionSet (A.extend Ω).range ⊂ logPreimage (A.extend Ω).range
          (traceBasisCp A b q emb) (PadicComplex q) := by
  obtain ⟨D,goodD⟩ := traceChartOfDim (powerBaseObject E) hE
  letI := endFiniteDimensional ↥(geometricEllipticEnd E (c.t Ω))
  have cm := ellipticCM_of_rank E (c.t Ω) ((endFiniteRank _).trans hd)
    (ellipticSurjective E (c.t Ω) milneE) hi
  obtain ⟨A,e,hvar,hπ,bij,simple,dim,rank,split⟩ :=
    trace_equivariant_exists W E f (c.t Ω) p hp hf c.ht perm (ellipticDimension E D goodD)
      c.e₅ c.e₁ cm (fun A H hclosed hc hgal hb ht =>
        polar_projection_connected A (milne A) H hc hb ht
          (projection A H hclosed hc hgal hb ht))
  obtain ⟨D4,hg,strict⟩ :=
    trace_scalar_package E A (c.t Ω) e D goodD hi hπ split rank
  let u := LinearEquiv.ofBijective (chartDerivative D4) hg.2
  exact ⟨A,e,hvar,hπ,split,⟨schemeTraceKernelEquiv A e split⟩,
    (schemeTraceRankTwoIff A e split).mp rank,bij,simple,dim,rank,
    ⟨(Pi.basisFun Ω (Fin 4)).map u.symm⟩,traceStrict_allBasisCp A D4 hg strict⟩

end
end Q484.Curve


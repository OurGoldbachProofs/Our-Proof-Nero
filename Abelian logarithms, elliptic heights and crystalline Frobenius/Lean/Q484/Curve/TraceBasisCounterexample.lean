import Q484.Curve.TraceActualExistence
import Q484.Curve.TraceBasisStrict
import Q484.Curve.EllipticCMRank
import Q484.Curve.EndFiniteRank
import Q484.Curve.PolarProjection
import Q484.Curve.EllipticSurjective
namespace Q484.Curve
open Module Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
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
  (t : E.pointsOver Ω ≃+ GeoPoints)
  (p : Fin 5 → (ambientBase W.variety Ω ⟶ ambientBase E.variety Ω))
  [∀ j, IsMonHom (p j)]
  (hp : IsLimit (Fan.mk (f := fun _ : Fin 5 => ambientBase E.variety Ω)
    (ambientBase W.variety Ω) p))
  (hf : (Over.pullback (fieldSpecMap ℚ Ω)).map f = ∏ j, p j)

local notation "E₀" => ambientBase E.variety Ω
local notation "coordE" => (AddEquiv.trans (AddEquiv.symm (extendedPoints E)) t)

include hp hf in
set_option maxHeartbeats 3500000 in
theorem trace_basis_counterexample [Module.Finite ℤ G] [Module.Finite ℤ B]
    (ht : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (x : E.pointsOver Ω),
      descentPointMap σ.toRingEquiv.toRingHom (t x) = t (σ • x))
    (perm : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (j : Fin 5),
      baseGaloisMap W Ω σ ≫ (p (absoluteFive σ j)).left = (p j).left ≫ baseGaloisMap E Ω σ)
    (hE : finrank ℚ (lieSpace E.variety E.origin) = 1)
    (e₅ : E.pointsOver DescentCompletion ≃+ L) (e₁ : E.pointsOver ℚ_[2] ≃+ C)
    (D : (powerBaseObject E).parameters (Fin 1)) (goodD : (powerBaseObject E).goodParameters D)
    (compat : ∀ (x : (powerBaseObject E).points)
      (hx : pointSupport (powerBaseObject E).variety x.toMul ∈ D.U),
      D.evalK x.toMul hx 0 = ellipticParameter (coordE x))
    [Module.Finite ℤ ↥(geometricEllipticEnd E t)]
    (hd : finrank ℤ ↥(geometricEllipticEnd E t) ≤ 2)
    (hi : ellipticCM algebraicI algebraicI_sq ∈ geometricEllipticEnd E t)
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
      Function.Bijective (algebraMap ℚ (rationalEnds A Ω)) ∧
      simpleOnGeometricSubgroups A Ω ∧
      finrank ℚ (lieSpace A.variety A.origin) = 4 ∧ finrank ℤ A.points = 2 ∧
      (∃ D4 : (powerBaseObject A).parameters (Fin 4),
        (powerBaseObject A).goodParameters D4) ∧
      ∀ (b : Basis (Fin 4) Ω (lieSpace (powerBaseObject A).variety (powerBaseObject A).origin))
        (q : ℕ) [Fact q.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
        [CompleteSpace k] [NormedAlgebra ℚ_[q] k] [Algebra Ω k],
        divisionSet (A.extend Ω).range ⊂ logPreimage (A.extend Ω).range
          (((powerBaseObject A).basisLog b q k).comp (extendedPoints A).toAddMonoidHom) k := by
  letI := endFiniteDimensional ↥(geometricEllipticEnd E t)
  have cm := ellipticCM_of_rank E t ((endFiniteRank _).trans hd)
    (ellipticSurjective E t milneE) hi
  obtain ⟨A,e,hvar,hπ,bij,simple,dim,rank,D4,hg,strict⟩ :=
    trace_actual_exists W E f t p hp hf ht perm hE e₅ e₁ D goodD compat cm
      (fun A H hclosed hc hgal hb ht' =>
        polar_projection_connected A (milne A) H hc hb ht'
          (projection A H hclosed hc hgal hb ht'))
  refine ⟨A,e,hvar,hπ,bij,simple,dim,rank,⟨D4,hg⟩,?_⟩
  intro b q _ k _ _ _ _ _
  obtain ⟨logA,hn,hs⟩ := strict q (k := k)
  exact traceStrict_basis A D4 hg b q logA hn hs

end
end Q484.Curve

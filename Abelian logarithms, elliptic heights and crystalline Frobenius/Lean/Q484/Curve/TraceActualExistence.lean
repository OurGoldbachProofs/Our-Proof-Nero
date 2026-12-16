import Q484.Curve.TraceActualPackage
import Q484.Curve.TraceFourfoldExistence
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
set_option maxHeartbeats 750000 in
theorem trace_actual_exists [Module.Finite ℤ G] [Module.Finite ℤ B]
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
    (cm : ∀ g : E₀ ⟶ E₀, IsMonHom g → ∃ a b : ℤ,
      ∀ x : schemePoints E₀ (fieldSource Ω),
        coordE (Additive.ofMul (x.toMul ≫ g)) =
          a • coordE x + b • ellipticCM algebraicI algebraicI_sq (coordE x))
    (poincare : ∀ A : AbelianVariety ℚ,
      letI := baseTopology A Ω
      ∀ H : AddSubgroup (A.pointsOver Ω),
        IsClosed (H : Set (A.pointsOver Ω)) → IsConnected (H : Set (A.pointsOver Ω)) →
        (∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ y ∈ H, σ • y ∈ H) → H ≠ ⊥ → H ≠ ⊤ →
        ∃ (n : ℕ) (g : endRing A Ω), 0 < n ∧ g * g = n • g ∧ g ≠ 0 ∧ g ≠ n • (1 : endRing A Ω)) :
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
      ∃ D4 : (powerBaseObject A).parameters (Fin 4),
        (powerBaseObject A).goodParameters D4 ∧
        ∀ (q : ℕ) [Fact q.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
          [CompleteSpace k] [NormedAlgebra ℚ_[q] k] [Algebra Ω k],
          ∃ logA : (powerBaseObject A).points →+ (Fin 4 → k),
            (powerBaseObject A).normalizedLog q D4 logA ∧
            divisionSet (A.extend Ω).range ⊂
              logPreimage (A.extend Ω).range (logA.comp (extendedPoints A).toAddMonoidHom) k := by
  obtain ⟨A,e,hvar,proj,bij,simple,dim,rank,strict⟩ :=
    trace_fourfold_exists W E f t p hp hf ht perm hE e₅ e₁ cm poincare
  exact ⟨A,e,hvar,proj,bij,simple,dim,rank,trace_actual_package E A t e D goodD compat proj strict⟩

end
end Q484.Curve

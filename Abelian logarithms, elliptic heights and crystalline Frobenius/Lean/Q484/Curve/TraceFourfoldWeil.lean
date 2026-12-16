import Q484.Curve.TraceFourfoldModel
import Q484.Curve.WeilKernelAxes
import Q484.Curve.FourPowerIso
import Q484.Curve.FourProduct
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
  (P : AbelianVariety Ω)
  (t : E.pointsOver Ω ≃+ GeoPoints)
  (p : Fin 5 → (ambientBase W.variety Ω ⟶ ambientBase E.variety Ω))
  [∀ j, IsMonHom (p j)]
  (hp : IsLimit (Fan.mk (f := fun _ : Fin 5 => ambientBase E.variety Ω)
    (ambientBase W.variety Ω) p))
  (hf : (Over.pullback (fieldSpecMap ℚ Ω)).map f = ∏ j, p j)
  (ρ : Fin 4 → (P.variety ⟶ ambientBase E.variety Ω))
  (hρ : IsLimit (Fan.mk (f := fun _ : Fin 4 => ambientBase E.variety Ω) P.variety ρ))

local notation "π₄" => (fun j : Fin 4 => kernelBaseι f Ω ≫ p (Fin.succ j))
local notation "iso₄" => (fourPowerIso W E f P π₄ ρ (fourProduct f Ω p hp hf) hρ)
local notation "over₄" => (fourPowerIso_over W E f P π₄ ρ (fourProduct f Ω p hp hf) hρ)
local notation "s" => (weilSplit W E t p hp)
local notation "tr₅" => (weilSplit_sum W E t p hp f hf)
local notation "A" => (kernelVariety W E f P iso₄ over₄)
local notation "e" => (kernelPointSplit W E f P iso₄ over₄ s t tr₅)
local notation "E₀" => ambientBase E.variety Ω
local notation "coordE" => (AddEquiv.trans (AddEquiv.symm (extendedPoints E)) t)

set_option maxHeartbeats 2800000 in
theorem trace_fourfold_of_weil [Module.Finite ℤ G] [Module.Finite ℤ B]
    (split : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (y : W.pointsOver Ω) (j : Fin 5),
      descentPointMap σ.toRingEquiv.toRingHom (s y j) = s (σ • y) (absoluteFive σ j))
    (ec : E.parameters (Fin 1)) (eg : E.goodParameters ec)
    (e₅ : E.pointsOver DescentCompletion ≃+ L) (e₁ : E.pointsOver ℚ_[2] ≃+ C)
    (chart : (A).parameters (Fin 4)) (good : (A).goodParameters chart)
    (cm : ∀ g : E₀ ⟶ E₀, IsMonHom g → ∃ a b : ℤ,
      ∀ x : schemePoints E₀ (fieldSource Ω),
        coordE (Additive.ofMul (x.toMul ≫ g)) =
          a • coordE x + b • ellipticCM algebraicI algebraicI_sq (coordE x))
    (reducibility :
      letI := baseTopology A Ω
      ∀ H : AddSubgroup ((A).pointsOver Ω),
        IsClosed (H : Set ((A).pointsOver Ω)) → IsConnected (H : Set ((A).pointsOver Ω)) →
        (∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ y ∈ H, σ • y ∈ H) → H ≠ ⊥ → H ≠ ⊤ →
        ∃ (n : ℕ) (g : endRing A Ω), 0 < n ∧ g * g = n • g ∧ g ≠ 0 ∧ g ≠ n • (1 : endRing A Ω)) :
    Function.Bijective (algebraMap ℚ (rationalEnds A Ω)) ∧
    simpleOnGeometricSubgroups A Ω ∧
    finrank ℚ (lieSpace (A).variety (A).origin) = 4 ∧
    finrank ℤ (A).points = 2 ∧
    ∀ (p : ℕ) [Fact p.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
      [NormedAlgebra ℚ_[p] k] (emb : Ω →+* k)
      (logA : (A).pointsOver Ω →+ (Fin 4 → k))
      (T : (Fin 4 → k) ≃ₗ[k] (Fin 4 → k)),
      (∀ x j, ParameterLimit (K := k) p (emb ∘ ellipticParameter)
        ((e x).val (Fin.succ j)) (T (logA x) j)) →
      divisionSet ((A).extend Ω).range ⊂ logPreimage ((A).extend Ω).range logA k := by
  exact trace_fourfold_model W E f P iso₄ over₄ s t tr₅ split ec eg e₅ e₁ chart good
    (fun i => kernelBaseι f Ω ≫ p i) (kernelAxis W E f p hp hf)
    (fun i => by unfold kernelBaseι; infer_instance) (fun j => by infer_instance)
    (kernelProjection_apply W E f P iso₄ over₄ t p hp hf)
    (kernelAxis_apply W E f P iso₄ over₄ t p hp hf) cm reducibility

end
end Q484.Curve


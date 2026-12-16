import Q484.Curve.TraceFourfoldWeil
import Q484.Curve.TraceCharts
import Q484.Curve.WeilGalois
import Q484.Curve.TraceLogWitness
import Q484.Rank.PowerExistence
import Q484.Rank.PowerBaseObject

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
theorem trace_fourfold_exists [Module.Finite ℤ G] [Module.Finite ℤ B]
    (ht : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (x : E.pointsOver Ω),
      descentPointMap σ.toRingEquiv.toRingHom (t x) = t (σ • x))
    (perm : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (j : Fin 5),
      baseGaloisMap W Ω σ ≫ (p (absoluteFive σ j)).left = (p j).left ≫ baseGaloisMap E Ω σ)
    (hE : finrank ℚ (lieSpace E.variety E.origin) = 1)
    (e₅ : E.pointsOver DescentCompletion ≃+ L) (e₁ : E.pointsOver ℚ_[2] ≃+ C)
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
      ∀ (q : ℕ) [Fact q.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
        [NormedAlgebra ℚ_[q] k] (emb : Ω →+* k)
        (logE : GeoPoints →+ k),
        (∀ x, ParameterLimit (K := k) q (emb ∘ ellipticParameter) x (logE x)) →
        divisionSet (A.extend Ω).range ⊂
          logPreimage (A.extend Ω).range (traceLogWitness e logE) k := by
  obtain ⟨P,ρ,_,⟨hρ⟩⟩ := existsAbelianPower (powerBaseObject E) (Fin 4)
  let π := fun j : Fin 4 => kernelBaseι f Ω ≫ p j.succ
  have hπ := fourProduct f Ω p hp hf
  let A := fourPowerKernelVariety W E f P π ρ hπ hρ
  haveI : ∀ i, IsMonHom (π i) := fun i => by unfold π kernelBaseι; infer_instance
  obtain ⟨⟨ec,eg⟩,⟨chart,good⟩⟩ := traceChartsOfMonPower E A hE π hπ
  let e := kernelPointSplit W E f P (fourPowerIso W E f P π ρ hπ hρ)
    (fourPowerIso_over W E f P π ρ hπ hρ) (weilSplit W E t p hp) t (weilSplit_sum W E t p hp f hf)
  obtain ⟨bij,simple,dim,rank,strict⟩ :=
    trace_fourfold_of_weil W E f P t p hp hf ρ hρ
      (weilSplit_galois W E t p hp ht perm) ec eg e₅ e₁ chart good cm (poincare A)
  refine ⟨A,e,rfl,⟨π, inferInstance, ⟨hπ⟩, ?_⟩,bij,simple,dim,rank,?_⟩
  · intro i x
    exact kernelProjection_apply W E f P (fourPowerIso W E f P π ρ hπ hρ)
      (fourPowerIso_over W E f P π ρ hπ hρ) t p hp hf i.succ x
  intro q _ k _ _ _ emb logE h
  exact strict q emb (traceLogWitness e logE) (LinearEquiv.refl k _)
    (traceLogWitness_limit q emb e logE h)

end
end Q484.Curve


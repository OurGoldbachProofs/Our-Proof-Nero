import Q484.Curve.TraceFourfoldCM
import Q484.Curve.ExtendedAxisCM
import Q484.Curve.KernelPointSplit
import Q484.Curve.LocalEllipticRank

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
  (iso : pullback (schemeKernel f).hom (fieldSpecMap ℚ Ω) ≅ P.variety.left)
  (hover : iso.hom ≫ P.variety.hom = pullback.snd _ _)
  (s : W.pointsOver Ω ≃+ (Fin 5 → GeoPoints)) (t : E.pointsOver Ω ≃+ GeoPoints)
  (tr : ∀ y : W.pointsOver Ω, t (mapFieldPoints f y) = ∑ j, s y j)

local notation "A" => (kernelVariety W E f P iso hover)
local notation "e" => (kernelPointSplit W E f P iso hover s t tr)
local notation "A₀" => ambientBase (schemeKernel f) Ω
local notation "E₀" => ambientBase E.variety Ω
local notation "splitA" => (AddEquiv.trans (AddEquiv.symm (extendedPoints A)) e)
local notation "coordE" => (AddEquiv.trans (AddEquiv.symm (extendedPoints E)) t)

set_option maxHeartbeats 2200000 in
theorem trace_fourfold_model [Module.Finite ℤ G] [Module.Finite ℤ B]
    (split : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (y : W.pointsOver Ω) (j : Fin 5),
      descentPointMap σ.toRingEquiv.toRingHom (s y j) = s (σ • y) (absoluteFive σ j))
    (ec : E.parameters (Fin 1)) (eg : E.goodParameters ec)
    (e₅ : E.pointsOver DescentCompletion ≃+ L) (e₁ : E.pointsOver ℚ_[2] ≃+ C)
    (chart : (A).parameters (Fin 4)) (good : (A).goodParameters chart)
    (π : Fin 5 → (A₀ ⟶ E₀)) (u : Fin 5 → (E₀ ⟶ A₀))
    (hπ : ∀ i, IsMonHom (π i)) (hu : ∀ j, IsMonHom (u j))
    (proj : ∀ i (x : schemePoints A₀ (fieldSource Ω)),
      coordE (Additive.ofMul (x.toMul ≫ π i)) = (splitA x).val i)
    (axis : ∀ j (x : schemePoints E₀ (fieldSource Ω)),
      splitA (Additive.ofMul (x.toMul ≫ u j)) = tracePair j 0 (coordE x))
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
  obtain ⟨⟨l,il,fl⟩,⟨c,ic,fc⟩⟩ := localEllipticLattices E ec eg e₅ e₁
  exact trace_fourfold_cm l il fl c ic fc A e
    (kernelPointSplit_galois W E f P iso hover s t tr split) chart good
    (extendedAxisCM A E e t π u hπ hu proj axis cm) reducibility

end
end Q484.Curve



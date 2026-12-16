import Q484.Curve.TraceGivenProduct
import Q484.Curve.ComplexCM
import Q484.Curve.PolarSubgroup
namespace Q484.Curve
open Module Q484.Spread Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)
local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)

variable [DecidableEq DescentField] [DecidableEq Ω] [DecidableEq DescentCompletion]
  [DecidableEq ℚ_[2]]
  (M : CounterModel)
local notation "Emb" => (DescentField →ₐ[ℚ] Ω)
local notation "E₀" => ambientBase M.E.variety Ω
local notation "coordE" => (AddEquiv.trans (AddEquiv.symm (extendedPoints M.E)) (M.c.t Ω))

/- §12.7–8. The shared elliptic model is the smooth projective cubic in Milne EC,
   II §§1–3 and III.3.18(a). The split Weil restriction below is indexed by the
   actual embeddings, as in Milne AG16 16.25–26 and BLR §7.6. The polar input
   is the restriction of an ample polarization to an abelian subvariety, in
   the form used in Rank.WaldschmidtPolar. The other inputs are Mordell–Weil,
   Milne AV §§8,12 and the characteristic-zero elliptic endomorphism bound. -/
set_option maxHeartbeats 1700000 in
theorem trace_polarized_counterexample [Module.Finite ℤ G] [Module.Finite ℤ B]
    (complexEmbedding : Ω →+* ℂ) (cm : ComplexCM M complexEmbedding)
    (milne : ∀ A : AbelianVariety ℚ, A.MilneFiniteFlat)
    (W : AbelianVariety ℚ) (u : Emb → (ambientBase W.variety Ω ⟶ E₀))
    (hu : ∀ j, IsMonHom (u j))
    (hprod : IsLimit (Fan.mk (f := fun _ : Emb => E₀) (ambientBase W.variety Ω) u))
    (hσ : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (j : Emb),
      baseGaloisMap W Ω σ ≫ (u (σ.toAlgHom.comp j)).left =
        (u j).left ≫ baseGaloisMap M.E Ω σ)
    (polar : ∀ (A C : AbelianVariety Ω) (i : C.variety ⟶ A.variety),
      IsMonHom i → IsClosedImmersion i.left →
      ∃ (D : AbelianVariety Ω) (φ : A.variety ⟶ D.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left) :
    ∃ (f : W.variety ⟶ M.E.variety) (_ : IsMonHom f),
      (Over.pullback (fieldSpecMap ℚ Ω)).map f = ∏ j, u j ∧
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
  obtain ⟨hfin,hd⟩ := complexCM_bound M complexEmbedding cm
  letI := hfin
  exact trace_given_product_counterexample M hd milne W u hu hprod hσ
    (polarOfImmersion (fun A C i hi => polar (powerBaseObject A) C i hi))

end
end Q484.Curve


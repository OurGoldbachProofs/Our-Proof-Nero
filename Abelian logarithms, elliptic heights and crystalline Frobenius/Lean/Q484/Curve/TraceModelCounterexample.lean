import Q484.Curve.TraceNaturalCounterexample
import Q484.Curve.ProjectionDescent
import Q484.Curve.WeilEmbeddingData
import Q484.Rank.CounterModel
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
theorem trace_model_counterexample [Module.Finite ℤ G] [Module.Finite ℤ B]
    [Module.Finite ℤ ↥(geometricEllipticEnd M.E (M.c.t Ω))]
    (hd : finrank ℤ ↥(geometricEllipticEnd M.E (M.c.t Ω)) ≤ 2)
    (milneE : (powerBaseObject M.E).MilneFiniteFlat)
    (milne : ∀ A : AbelianVariety ℚ, A.MilneFiniteFlat)
    (weil : ∀ E : AbelianVariety ℚ,
      ∃ (W : AbelianVariety ℚ) (f : W.variety ⟶ E.variety)
        (u : Emb → (ambientBase W.variety Ω ⟶ ambientBase E.variety Ω)),
        IsMonHom f ∧ (∀ j, IsMonHom (u j)) ∧
        Nonempty (IsLimit (Fan.mk (f := fun _ : Emb => ambientBase E.variety Ω)
          (ambientBase W.variety Ω) u)) ∧
        (Over.pullback (fieldSpecMap ℚ Ω)).map f = (∏ j, u j) ∧
        ∀ (σ : Ω ≃ₐ[ℚ] Ω) (j : Emb),
          baseGaloisMap W Ω σ ≫ (u (σ.toAlgHom.comp j)).left =
            (u j).left ≫ baseGaloisMap E Ω σ)
    (polar : ∀ A : AbelianVariety ℚ,
      letI := baseTopology A Ω
      ∀ H : AddSubgroup (A.pointsOver Ω),
        IsClosed (H : Set (A.pointsOver Ω)) → IsConnected (H : Set (A.pointsOver Ω)) →
        H ≠ ⊥ → H ≠ ⊤ →
        ∃ (C D : AbelianVariety Ω) (r : C.points ≃+ H)
          (i : C.variety ⟶ (powerBaseObject A).variety) (_ : IsMonHom i)
          (φ : (powerBaseObject A).variety ⟶ D.variety),
          IsMonHom φ ∧ (∀ x : C.points,
            (extendedPoints A).symm (Additive.ofMul (x.toMul ≫ i)) = H.subtype (r x)) ∧
          IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left) :
    ∃ (W : AbelianVariety ℚ) (f : W.variety ⟶ M.E.variety) (_ : IsMonHom f),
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
  obtain ⟨W,f,u,hf,hu,⟨hprod⟩,htrace,hσ⟩ := weil M.E
  letI : IsMonHom f := hf
  letI : ∀ j, IsMonHom (u (algebraicFive j)) := fun j => hu _
  obtain ⟨tr,perm⟩ := weil_embedding_data W M.E f u htrace hσ
  exact ⟨W,f,hf,trace_natural_counterexample W M.E f M.c (fun j => u (algebraicFive j))
    (reindexWeilProduct algebraicFive u hprod) tr perm M.hE hd M.hi milneE milne
    (trace_projection_of_polarization polar)⟩

end
end Q484.Curve


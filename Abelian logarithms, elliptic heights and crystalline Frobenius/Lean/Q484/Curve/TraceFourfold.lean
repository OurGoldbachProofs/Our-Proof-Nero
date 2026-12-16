import Q484.Curve.IndexSchemeConclusion
namespace Q484.Curve
open Module Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section

private abbrev ACField := AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve (AlgebraicClosure ℚ))
local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve DescentCompletion)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

set_option maxHeartbeats 800000 in
theorem trace_fourfold
    [DecidableEq DescentField] [DecidableEq (AlgebraicClosure ℚ)] [DecidableEq DescentCompletion] [DecidableEq ℚ_[2]]
    [Module.Finite ℤ G] [Module.Finite ℤ B]
    (l : (Fin 5 → ℤ_[2]) →+ L) (il : Function.Injective l)
    (fl : traceIndexFinite (X := Fin 5 → ℤ_[2]) (Y := L) l)
    (c : (Fin 1 → ℤ_[2]) →+ C) (ic : Function.Injective c)
    (fc : traceIndexFinite (X := Fin 1 → ℤ_[2]) (Y := C) c)
    (A : AbelianVariety ℚ)
    (e : A.pointsOver ACField ≃+ geometricTrace GeoPoints)
    (he : ∀ (σ : ACField ≃ₐ[ℚ] ACField) (x : A.pointsOver ACField) (j : Fin 5),
      descentPointMap σ.toRingEquiv.toRingHom ((e x).val j) = (e (σ • x)).val (absoluteFive σ j))
    (chart : A.parameters (Fin 4)) (good : A.goodParameters chart)
    (r : rationalEnds A ACField →ₗ[ℚ]
      (Module.End ℚ sumZeroFive × Module.End ℚ sumZeroFive))
    (faithful : Function.Injective r) (unit : r 1 = (1,0))
    (gal : ∀ (e : rationalEnds A ACField)
      (σ : ACField ≃ₐ[ℚ] ACField) (x y : sumZeroFive),
      (∀ i, y.val (absoluteFive σ i) = x.val i) → ∀ i,
      (((r e).1 y).val (absoluteFive σ i) : ACField) +
        ((r e).2 y).val (absoluteFive σ i) * algebraicI =
        σ ((((r e).1 x).val i : ACField) + ((r e).2 x).val i * algebraicI))
    (reducibility :
      letI := baseTopology A ACField
      ∀ H : AddSubgroup (A.pointsOver ACField),
        IsClosed (H : Set (A.pointsOver ACField)) →
        IsConnected (H : Set (A.pointsOver ACField)) →
        (∀ σ : ACField ≃ₐ[ℚ] ACField, ∀ y ∈ H, σ • y ∈ H) →
        H ≠ ⊥ → H ≠ ⊤ →
        ∃ e : rationalEnds A ACField, e * e = e ∧ e ≠ 0 ∧ e ≠ 1) :
    Function.Bijective (algebraMap ℚ (rationalEnds A ACField)) ∧
    simpleOnGeometricSubgroups A ACField ∧
    finrank ℚ (lieSpace A.variety A.origin) = 4 ∧
    finrank ℤ A.points = 2 ∧
    ∀ (p : ℕ) [Fact p.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
      [NormedAlgebra ℚ_[p] k] (emb : ACField →+* k)
      (logA : A.pointsOver ACField →+ (Fin 4 → k))
      (T : (Fin 4 → k) ≃ₗ[k] (Fin 4 → k)),
      (∀ x j, Q484.Geometry.ParameterLimit (K := k) p (emb ∘ ellipticParameter)
        ((e x).val (Fin.succ j)) (T (logA x) j)) →
      divisionSet (A.extend ACField).range ⊂ logPreimage (A.extend ACField).range logA k := by
  letI : Nontrivial (rationalEnds A ACField) := by
    refine ⟨1,0,fun h => ?_⟩
    have hr := congrArg r h
    rw [unit,map_zero] at hr
    have hz := congrArg (fun z : Module.End ℚ sumZeroFive × Module.End ℚ sumZeroFive =>
      (z.1 (centeredFive 0)).val 0) hr
    change (centeredFive 0).val 0 = 0 at hz
    norm_num [centeredFive] at hz
  obtain ⟨bij,simplicity⟩ := trace_scheme_simple A r faithful unit gal reducibility
  let ev : lieSpace A.variety A.origin →ₗ[ℚ] (Fin 4 → ℚ) :=
    LinearMap.pi fun j => (LinearMap.proj (chart.germ j)).comp (Lie.eval A.variety A.origin)
  have dim := (LinearEquiv.ofBijective ev good.2).finrank_eq
  refine ⟨bij,simplicity,?_,index_scheme_rank_and_strict l il fl c ic fc A e he⟩
  simpa using dim

end
end Q484.Curve





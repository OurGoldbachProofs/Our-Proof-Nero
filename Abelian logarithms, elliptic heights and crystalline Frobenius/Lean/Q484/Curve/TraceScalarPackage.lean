import Q484.Curve.EllipticScalarLog
import Q484.Curve.TraceProjectionLog
import Q484.Curve.TraceScalarStrict
namespace Q484.Curve
open Module Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)


set_option maxHeartbeats 1600000 in
theorem trace_scalar_package [DecidableEq Ω] (E A : AbelianVariety ℚ)
    (t : E.pointsOver Ω ≃+ GeoPoints) (e : A.pointsOver Ω ≃+ geometricTrace GeoPoints)
    (D : (powerBaseObject E).parameters (Fin 1)) (goodD : (powerBaseObject E).goodParameters D)
    (hi : ellipticCM algebraicI algebraicI_sq ∈ geometricEllipticEnd E t)
    (proj : ∃ π : Fin 4 → (ambientBase A.variety Ω ⟶ ambientBase E.variety Ω),
      (∀ i, IsMonHom (π i)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Fin 4 => ambientBase E.variety Ω)
        (ambientBase A.variety Ω) π)) ∧
      ∀ i (x : schemePoints (ambientBase A.variety Ω) (fieldSource Ω)),
        t ((extendedPoints E).symm (Additive.ofMul (x.toMul ≫ π i))) =
          (e ((extendedPoints A).symm x)).val (Fin.succ i))
    (split : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (x : A.pointsOver Ω) (j : Fin 5),
      descentPointMap σ.toRingEquiv.toRingHom ((e x).val j) =
        (e (σ • x)).val (absoluteFive σ j))
    (rank : finrank ℤ A.points = 2) :
      ∃ D4 : (powerBaseObject A).parameters (Fin 4),
        (powerBaseObject A).goodParameters D4 ∧
        ∀ (q : ℕ) [Fact q.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
          [CompleteSpace k] [NormedAlgebra ℚ_[q] k] [Algebra Ω k],
          ∃ logA : (powerBaseObject A).points →+ (Fin 4 → k),
            (powerBaseObject A).normalizedLog q D4 logA ∧
            divisionSet (A.extend Ω).range ⊂
              logPreimage (A.extend Ω).range (logA.comp (extendedPoints A).toAddMonoidHom) k := by
  obtain ⟨π,hmon,⟨hπ⟩,hcoords⟩ := proj
  let π' : Fin 4 → ((powerBaseObject A).variety ⟶ (powerBaseObject E).variety) := π
  letI : ∀ i, IsMonHom (π' i) := hmon
  refine ⟨tracePullbackChart E A π' D,tracePullbackGood E A π' D hπ goodD,?_⟩
  intro q _ k _ _ _ _ _
  obtain ⟨logA,hn,_⟩ := (powerBaseObject A).exists_unique_normalizedLog (L := k) q
    (tracePullbackChart E A π' D) (tracePullbackGood E A π' D hπ goodD)
  obtain ⟨logE,he,_⟩ := (powerBaseObject E).exists_unique_normalizedLog (L := k) q D goodD
  obtain ⟨a,ha⟩ := ellipticScalarLog E t hi D goodD q logE he
  let eE : GeoPoints ≃+ (powerBaseObject E).points := t.symm.trans (extendedPoints E)
  let L : GeoPoints →+ k := {
    toFun := fun x => logE (eE x) 0
    map_zero' := by simp
    map_add' := by intros; simp }
  have hlog : logA.comp (extendedPoints A).toAddMonoidHom = (traceLog L).comp e.toAddMonoidHom := by
    apply AddMonoidHom.ext
    intro x
    funext j
    exact traceProjectionLog E A t e π' hπ hcoords D goodD q logA hn logE he x j
  refine ⟨logA,hn,?_⟩
  rw [hlog]
  exact traceScalarStrict A e split rank k L a ha

end
end Q484.Curve


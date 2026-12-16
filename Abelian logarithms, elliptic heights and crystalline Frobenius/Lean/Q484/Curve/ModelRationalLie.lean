import Q484.Curve.ModelBaseObject
import Q484.Curve.FieldEndLog
import Q484.Curve.FieldEndRepresentation
import Q484.Curve.DifferentialRing
import Q484.Curve.PullbackTraceChart
import Q484.Rank.PowerPullComp
import Q484.Spread.ChartEquiv
import Q484.Geometry.LieFinite

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Spread Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable (B : AbelianVariety ℚ) (F : Type) [Field F] [CharZero F]

private theorem modelPullComp (A : AbelianVariety F)
    (f : A.variety.left ⟶ A.variety.left) (π : A.variety.left ⟶ B.variety.left)
    (fg : A.variety.left ⟶ B.variety.left) (eq : fg = f ≫ π)
    (hf : A.origin.left ≫ f = fieldSpecMap F F ≫ A.origin.left)
    (hπ : A.origin.left ≫ π = fieldSpecMap ℚ F ≫ B.origin.left)
    (hfg : A.origin.left ≫ fg = fieldSpecMap ℚ F ≫ B.origin.left)
    (a : Lie.localRing B.variety B.origin) :
    localPull (X := B.variety) (Y := A.variety) (e := B.origin) (d := A.origin) fg hfg a =
    localPull (X := A.variety) (Y := A.variety) (e := A.origin) (d := A.origin) f hf
      (localPull (X := B.variety) (Y := A.variety) (e := B.origin) (d := A.origin) π hπ a) := by
  subst fg
  obtain ⟨C, hC⟩ := chart_of_germs B.variety B.origin (fun _ : Unit => a)
  have ha : C.germ () = a := hC ()
  rw [← ha, localPull_germ C (f ≫ π) hfg, localPull_germ C π hπ,
    localPull_germ (pullChart C π hπ) f hf]
  rfl

variable [Algebra.IsAlgebraic ℚ F]

instance modelBaseIso_invMon : IsMonHom (modelBaseIso B F).inv := by
  change IsMonHom (𝟙 (ambientBase B.variety F))
  infer_instance

theorem modelRationalLie [IsAlgClosed F]
    (div : ∀ n : ℕ, 0 < n → Function.Surjective (fun x : B.pointsOver F => n • x)) :
    ∃ (r₀ : fieldEndRing B F →+* Module.End ℚ (lieSpace B.variety B.origin))
      (T : (F ⊗[ℚ] lieSpace B.variety B.origin) ≃ₗ[F]
        lieSpace (modelBaseObject B F).variety (modelBaseObject B F).origin),
      ∀ g : B.variety ⟶ B.variety, ∀ [IsMonHom g],
      r₀ (fieldEnd B F g) = factorDifferential B B g ∧
      ∀ v, factorDifferential (modelBaseObject B F) (modelBaseObject B F)
        (fieldEndLift (modelBaseObject B F) B (modelBaseIso B F) g) (T (1 ⊗ₜ[ℚ] v)) =
        T (1 ⊗ₜ[ℚ] (r₀ (fieldEnd B F g) v)) := by
  obtain ⟨r, hr⟩ := fieldEndRepresentation (S := Module.End ℚ (lieSpace B.variety B.origin))
    B F div (fun g _ => factorDifferential B B g) (factorDifferential_id B)
    (fun f g _ _ _ => factorDifferential_add B B f g)
    (fun f g _ _ => factorDifferential_comp B B B g f)
  let A := modelBaseObject B F
  let π : A.variety.left ⟶ B.variety.left := pullback.fst B.variety.hom (fieldSpecMap ℚ F)
  have hp : IsPullback π A.variety.hom B.variety.hom (fieldSpecMap ℚ F) :=
    IsPullback.of_hasPullback _ _
  have hπ : A.origin.left ≫ π = fieldSpecMap ℚ F ≫ B.origin.left := by
    have h := congrArg (fun z : B.pointsOver F => z.toMul.left)
      ((map_zero (modelPointEquiv A B (modelBaseIso B F))).trans (map_zero (B.extend F)).symm)
    change (A.origin.left ≫ 𝟙 _) ≫ π = fieldSpecMap ℚ F ≫ B.origin.left at h
    rwa [Category.comp_id] at h
  letI := lieSpace_finite B.variety B.origin
  obtain ⟨T, hT⟩ := tangent_equiv (X := B.variety) (Y := A.variety)
    (e := B.origin) (d := A.origin) π hπ hp
  refine ⟨r,T,?_⟩
  intro g hg
  refine ⟨hr g,?_⟩
  intro v
  rw [hr g]
  let f := fieldEndLift A B (modelBaseIso B F) g
  have hs : π ≫ g.left = f.left ≫ π := by
    change π ≫ g.left = (𝟙 _ ≫ ((Over.pullback (fieldSpecMap ℚ F)).map g).left ≫ 𝟙 _) ≫ π
    rw [Category.comp_id, Category.id_comp]
    exact (pullback.lift_fst _ _ _).symm
  have hfg : A.origin.left ≫ (π ≫ g.left) = fieldSpecMap ℚ F ≫ B.origin.left := by
    rw [← Category.assoc,hπ,Category.assoc]
    exact congrArg (fun z : fieldSource ℚ ⟶ B.variety => fieldSpecMap ℚ F ≫ z.left)
      (MonObj.one_comp (X := fieldSource ℚ) g)
  apply tangent_restrict_injective (X := B.variety) (Y := A.variety)
    (e := B.origin) (d := A.origin) π hπ hp
  intro a
  unfold factorDifferential
  rw [hT, traceProjectionEval, traceProjectionEval,
    ← modelPullComp B F A f.left π _ hs
      (TraceTangent.tangentProjection_origin A.variety A.variety A.origin A.origin f
        (MonObj.one_comp (X := fieldSource F) f)) hπ hfg a,
    localPull_power_comp B B F A π g.left _ rfl hπ
      (TraceTangent.tangentProjection_origin B.variety B.variety B.origin B.origin g
        (MonObj.one_comp (X := fieldSource ℚ) g)) hfg a, hT]

end
end Q484.Curve

import Q484.Curve.JacobianHigh

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Spread Q484.TangentBase
open scoped CategoryTheory.MonObj
noncomputable section

variable {F I : Type} [Field F] (A : I → AbelianVariety F) (e : I → ℕ)
    (P : AbelianVariety F)
    (ρ : ∀ j : Σ i, Fin (e i), P.variety ⟶ (A j.1).variety) [∀ j, IsMonHom (ρ j)]
    (h : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (A j.1).variety) P.variety ρ))

def mixedLieMap : lieSpace P.variety P.origin →ₗ[F]
    (∀ i, Fin (e i) → lieSpace (A i).variety (A i).origin) :=
  LinearMap.pi fun i => LinearMap.pi fun b =>
    TraceTangent.tangentProjection _ _ _ _ (ρ ⟨i,b⟩)
      (MonObj.one_comp (X := fieldSource F) (ρ ⟨i,b⟩))

theorem mixedLieMap_point (x : lieSpace P.variety P.origin) (i : I) (b : Fin (e i)) :
    tangentPoint (mixedLieMap A e P ρ x i b) = tangentPoint x ≫ (ρ ⟨i,b⟩).left :=
  (TraceTangent.projected_exists (A i).variety P.variety (A i).origin P.origin
    (ρ ⟨i,b⟩) (MonObj.one_comp (X := fieldSource F) (ρ ⟨i,b⟩)) x).choose_spec

include h in
set_option maxHeartbeats 1400000 in
theorem mixedLieMap_bijective : Function.Bijective (mixedLieMap A e P ρ) := by
  constructor
  · intro v w hvw
    let X := Over.mk (dualProjection F)
    let u (x : lieSpace P.variety P.origin) : X ⟶ P.variety :=
      Over.homMk (tangentPoint x) (tangentPoint_base x)
    have he : u v = u w := by
      apply Fan.IsLimit.hom_ext h
      rintro ⟨i,b⟩
      apply Over.OverMorphism.ext
      change tangentPoint v ≫ (ρ ⟨i,b⟩).left = tangentPoint w ≫ (ρ ⟨i,b⟩).left
      rw [← mixedLieMap_point A e P ρ v i b, ← mixedLieMap_point A e P ρ w i b, hvw]
    exact tangentPoint_injective (congrArg (fun f : X ⟶ P.variety => f.left) he)
  · intro v
    let T := Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom F F)))
    let z : fieldSource F ⟶ T := Over.homMk (dualZeroSection F) (by
      change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom F F F).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom F F)) = 𝟙 (Spec (.of F))
      rw [← Spec.map_comp, ← Spec.map_id]
      rfl)
    let u : ∀ j : Σ i, Fin (e i), T ⟶ (A j.1).variety := fun j =>
      Over.homMk (tangentPoint (v j.1 j.2)) (tangentPoint_base (v j.1 j.2))
    let w : T ⟶ P.variety := Fan.IsLimit.lift h u
    have hw : ∀ j, w ≫ ρ j = u j := fun j => Fan.IsLimit.fac h u j
    have hz : z ≫ w = P.origin := by
      apply Fan.IsLimit.hom_ext h
      intro j
      change (z ≫ w) ≫ ρ j = P.origin ≫ ρ j
      rw [Category.assoc, hw, show P.origin ≫ ρ j = (A j.1).origin from
        MonObj.one_comp (X := fieldSource F) (ρ j)]
      apply Over.OverMorphism.ext
      exact tangentPoint_zero (v j.1 j.2)
    obtain ⟨x,hx⟩ := tangentPoint_exists (A := P.variety) (e := P.origin) w.left
      (congrArg (fun f : fieldSource F ⟶ P.variety => f.left) hz) (Over.w w)
    refine ⟨x, ?_⟩
    funext i b
    apply tangentPoint_injective
    rw [mixedLieMap_point, hx]
    exact congrArg (fun f : T ⟶ (A i).variety => f.left) (hw ⟨i,b⟩)

def mixedLieEquiv : lieSpace P.variety P.origin ≃ₗ[F]
    (∀ i, Fin (e i) → lieSpace (A i).variety (A i).origin) :=
  LinearEquiv.ofBijective (mixedLieMap A e P ρ) (mixedLieMap_bijective A e P ρ h)

theorem mixedLieEquiv_point (x : lieSpace P.variety P.origin) (i : I) (b : Fin (e i)) :
    tangentPoint (mixedLieEquiv A e P ρ h x i b) = tangentPoint x ≫ (ρ ⟨i,b⟩).left :=
  mixedLieMap_point A e P ρ x i b

theorem mixedLieEquiv_eval (x : lieSpace P.variety P.origin) (i : I) (b : Fin (e i))
    (r : Lie.localRing (A i).variety (A i).origin) :
    Lie.eval (A i).variety (A i).origin (mixedLieEquiv A e P ρ h x i b) r =
      Lie.eval P.variety P.origin x
        (localPull (X := (A i).variety) (Y := P.variety) (e := (A i).origin) (d := P.origin)
          (ρ ⟨i,b⟩).left (TraceTangent.tangentProjection_origin _ _ _ _ (ρ ⟨i,b⟩)
            (MonObj.one_comp (X := fieldSource F) (ρ ⟨i,b⟩))) r) := by
  have heq := (mixedLieEquiv_point A e P ρ h x i b).trans
    (tangentPoint_proj (X := (A i).variety) (Y := P.variety) (e := (A i).origin) (d := P.origin)
      (ρ ⟨i,b⟩).left (TraceTangent.tangentProjection_origin _ _ _ _ (ρ ⟨i,b⟩)
        (MonObj.one_comp (X := fieldSource F) (ρ ⟨i,b⟩))) x)
  have he := Spec.map_injective
    ((cancel_mono ((A i).variety.left.fromSpecStalk (pointSupport (A i).variety (A i).origin))).mp heq)
  exact congrArg (fun f : Lie.localRing (A i).variety (A i).origin ⟶ CommRingCat.of (DualNumber F) =>
    (f r).snd) he

theorem mixedLieEquiv_apply (x : lieSpace P.variety P.origin) (i : I) (b : Fin (e i)) :
    mixedLieEquiv A e P ρ h x i b = factorDifferential (A i) P (ρ ⟨i,b⟩) x := rfl

theorem mixedLieEquiv_comp (B : AbelianVariety F) (f : B.variety ⟶ P.variety)
    [IsMonHom f] (i : I) (b : Fin (e i)) (g : B.variety ⟶ (A i).variety) [IsMonHom g]
    (fac : f ≫ ρ ⟨i,b⟩ = g) (x : lieSpace B.variety B.origin) :
    mixedLieEquiv A e P ρ h (factorDifferential P B f x) i b =
      factorDifferential (A i) B g x := by
  apply tangentPoint_injective
  have hf : tangentPoint (factorDifferential P B f x) = tangentPoint x ≫ f.left :=
    (TraceTangent.projected_exists P.variety B.variety P.origin B.origin f
      (MonObj.one_comp (X := fieldSource F) f) x).choose_spec
  have hg : tangentPoint (factorDifferential (A i) B g x) = tangentPoint x ≫ g.left :=
    (TraceTangent.projected_exists (A i).variety B.variety (A i).origin B.origin g
      (MonObj.one_comp (X := fieldSource F) g) x).choose_spec
  rw [mixedLieEquiv_point, hf, hg, Category.assoc, ← fac]
  rfl

end
end Q484.Curve

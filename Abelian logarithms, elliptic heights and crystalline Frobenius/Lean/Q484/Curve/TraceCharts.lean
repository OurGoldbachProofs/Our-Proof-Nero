import Q484.Geometry.ChartExistence
import Q484.Rank.LieDimension
import Q484.Rank.PowerFiniteLie
import Q484.TangentBase.Basis
import Q484.TangentBase.Group

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Spread Q484.TangentBase Module
open scoped CategoryTheory.MonObj
noncomputable section

theorem traceChartOfDim {K : Type} [Field K] (A : AbelianVariety K) {d : ℕ}
    (h : finrank K (lieSpace A.variety A.origin) = d) :
    ∃ C : A.parameters (Fin d), A.goodParameters C := by
  obtain ⟨g,C,hC⟩ := A.exists_goodParameters
  have he : g = d := by simpa using (Q484.Rank.card_eq_lie_finrank A C hC).trans h
  subst g
  exact ⟨C,hC⟩

namespace TraceTangent

variable {K : Type} [Field K] (A P : Over (Spec (.of K)))
    (a : fieldSource K ⟶ A) (b : fieldSource K ⟶ P)

section
variable (π : P ⟶ A) (hπ : b ≫ π = a)
include hπ

theorem tangentProjection_origin :
    b.left ≫ π.left = fieldSpecMap K K ≫ a.left := by
  have hi : fieldSpecMap K K = 𝟙 (Spec (.of K)) := by
    change Spec.map (𝟙 (CommRingCat.of K)) = _
    rw [Spec.map_id]
  rw [hi, Category.id_comp]
  exact congrArg (fun u : fieldSource K ⟶ A => u.left)
    hπ

theorem projected_exists (v : lieSpace P b) :
    ∃ w : lieSpace A a, tangentPoint w = tangentPoint v ≫ π.left := by
  apply tangentPoint_exists
  · rw [← Category.assoc, tangentPoint_zero]
    exact congrArg (fun u : fieldSource K ⟶ A => u.left)
      hπ
  · rw [Category.assoc, Over.w π]
    exact tangentPoint_base v

private theorem projected_eval (v : lieSpace P b)
    (r : Lie.localRing A a) :
    Lie.eval A a (projected_exists A P a b π hπ v).choose r =
      Lie.eval P b v
        (localPull (X := A) (Y := P) (e := a) (d := b)
          π.left (tangentProjection_origin A P a b π hπ) r) := by
  have h := (projected_exists A P a b π hπ v).choose_spec.trans
    (tangentPoint_proj (X := A) (Y := P) (e := a) (d := b)
      π.left (tangentProjection_origin A P a b π hπ) v)
  have he := Spec.map_injective
    ((cancel_mono (A.left.fromSpecStalk (pointSupport A a))).mp h)
  exact congrArg (fun f : Lie.localRing A a ⟶ CommRingCat.of (DualNumber K) =>
    (f r).snd) he

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

omit hπ in
private theorem proj_ext (v w : lieSpace A a)
    (h : ∀ r, Lie.eval A a v r = Lie.eval A a w r) :
    v = w := by
  unfold lieSpace at v w ⊢
  apply Derivation.ext
  exact h

omit hπ in
def tangentProjection (h₀ : b ≫ π = a) : lieSpace P b →ₗ[K] lieSpace A a where
  toFun v := (projected_exists A P a b π h₀ v).choose
  map_add' v w := by
    apply proj_ext A a
    intro r
    simp only [projected_eval A P a b π h₀, map_add, Pi.add_apply]
  map_smul' c v := by
    apply proj_ext A a
    intro r
    simp only [RingHom.id_apply, projected_eval A P a b π h₀, map_smul, Pi.smul_apply]

end

theorem tangentFan
    {I : Type} (π : I → (P ⟶ A)) (hπ : ∀ i, b ≫ π i = a)
    (h : IsLimit (Fan.mk (f := fun _ : I => A) P π))
    (v : I → lieSpace A a) :
    ∃ w : Spec (.of (DualNumber K)) ⟶ P.left,
      w ≫ P.hom = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)) ∧
      dualZeroSection K ≫ w = b.left ∧ ∀ i, w ≫ (π i).left = tangentPoint (v i) := by
  let T := Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)))
  let z : fieldSource K ⟶ T := Over.homMk (dualZeroSection K) (by
    change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)) = 𝟙 (Spec (.of K))
    rw [← Spec.map_comp, ← Spec.map_id]
    rfl)
  let u : I → (T ⟶ A) := fun i =>
    Over.homMk (tangentPoint (v i)) (tangentPoint_base (v i))
  let w : T ⟶ P := Fan.IsLimit.lift h u
  have hw : ∀ i, w ≫ π i = u i := fun i => Fan.IsLimit.fac h u i
  have hz : z ≫ w = b := by
    apply Fan.IsLimit.hom_ext h
    intro i
    change (z ≫ w) ≫ π i = b ≫ π i
    rw [Category.assoc, hw, hπ i]
    apply Over.OverMorphism.ext
    exact tangentPoint_zero (v i)
  exact ⟨w.left, Over.w w, congrArg (fun f : fieldSource K ⟶ P => f.left) hz,
    fun i => congrArg (fun f : T ⟶ A => f.left) (hw i)⟩

variable {I : Type}
  (π : I → (P ⟶ A)) (hπ : ∀ i, b ≫ π i = a)
  (h : IsLimit (Fan.mk (f := fun _ : I => A) P π))
  (d : I → lieSpace P b →ₗ[K] lieSpace A a)
  (hd : ∀ i v, tangentPoint (d i v) = tangentPoint v ≫ (π i).left)

include hπ h hd in
theorem liePower_bijective : Function.Bijective (LinearMap.pi d) := by
  constructor
  · intro v w hvw
    let X := Over.mk (dualProjection K)
    let u (x : lieSpace P b) : X ⟶ P :=
      Over.homMk (tangentPoint x) (tangentPoint_base x)
    have he : u v = u w := by
      apply Fan.IsLimit.hom_ext h
      intro i
      apply Over.OverMorphism.ext
      change tangentPoint v ≫ (π i).left = tangentPoint w ≫ (π i).left
      rw [← hd, ← hd]
      exact congrArg tangentPoint (congrFun hvw i)
    exact tangentPoint_injective (congrArg (fun f : X ⟶ P => f.left) he)
  · intro v
    obtain ⟨w, hb, hz, hp⟩ := tangentFan A P a b π hπ h v
    obtain ⟨x, hx⟩ := tangentPoint_exists (A := P) (e := b) w hz hb
    refine ⟨x, funext fun i => ?_⟩
    change d i x = v i
    apply tangentPoint_injective
    rw [hd, hx, hp]

end TraceTangent

private abbrev Ω := AlgebraicClosure ℚ

section
variable (E A : AbelianVariety ℚ)
    (hE : finrank ℚ (lieSpace E.variety E.origin) = 1)
    (π : Fin 4 → (ambientBase A.variety Ω ⟶ ambientBase E.variety Ω))
    (hπ : IsLimit (Fan.mk (f := fun _ : Fin 4 => ambientBase E.variety Ω)
      (ambientBase A.variety Ω) π))

set_option maxHeartbeats 1400000 in
include hE hπ in
theorem traceChartsOfPower
    (h0 : ∀ i, baseOrigin Ω A.origin ≫ π i = baseOrigin Ω E.origin) :
    (∃ C : E.parameters (Fin 1), E.goodParameters C) ∧
    (∃ D : A.parameters (Fin 4), A.goodParameters D) := by
  obtain ⟨C,hC⟩ := traceChartOfDim E hE
  obtain ⟨g,D,hD⟩ := A.exists_goodParameters
  let d := fun i => TraceTangent.tangentProjection _ _ _ _ (π i) (h0 i)
  have bij := TraceTangent.liePower_bijective _ _ _ _ π h0 hπ d
    (fun i v => (TraceTangent.projected_exists _ _ _ _ (π i) (h0 i) v).choose_spec)
  let e := LinearEquiv.ofBijective (LinearMap.pi d) bij
  let f := (baseCoordinates Ω D hD).symm.trans
    (e.trans (LinearEquiv.piCongrRight fun _ => baseCoordinates Ω C hC))
  have he := f.finrank_eq
  rw [Module.finrank_pi, Module.finrank_pi_fintype] at he
  simp at he
  subst g
  exact ⟨⟨C,hC⟩, ⟨D,hD⟩⟩

theorem traceBaseOriginOne (B : AbelianVariety ℚ) : baseOrigin Ω B.origin = 1 := by
  have h : fieldPointArrow ℚ Ω ≫ B.origin = 1 :=
    MonObj.comp_one (M := B.variety) (fieldPointArrow ℚ Ω)
  unfold baseOrigin
  rw [h]
  apply mul_left_cancel (a := ambientBasePoint (L := Ω) (1 : Over.mk (fieldSpecMap ℚ Ω) ⟶ B.variety))
  rw [← ambientBasePoint_mul, one_mul, mul_one]

include hE hπ in
theorem traceChartsOfMonPower [∀ i, IsMonHom (π i)] :
    (∃ C : E.parameters (Fin 1), E.goodParameters C) ∧
    (∃ D : A.parameters (Fin 4), A.goodParameters D) := by
  apply traceChartsOfPower E A hE π hπ
  intro i
  rw [traceBaseOriginOne,traceBaseOriginOne]
  exact MonObj.one_comp (X := fieldSource Ω) (π i)

end
end
end Q484.Curve



import Q484.Curve.MixedAction
import Q484.Rank.BaseGalois
import Q484.Rank.PowerBaseChange

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
variable {K J : Type} [Field K] (A : J → AbelianVariety K) (P : AbelianVariety K)
    (π : ∀ j, P.variety ⟶ (A j).variety) [∀ j, IsMonHom (π j)]
    (h : IsLimit (Fan.mk (f := fun j => (A j).variety) P.variety π))

set_option maxHeartbeats 1800000 in
theorem mixedAction_continuous (G : Type*) [Group G] [∀ j, DistribMulAction G (A j).points]
    (σ : G) (baseIn baseOut : Spec (.of K) ⟶ Spec (.of K)) (hi : baseIn ≫ baseOut = 𝟙 _)
    (f : ∀ j, (A j).variety.left ⟶ (A j).variety.left)
    (hf : ∀ j, f j ≫ (A j).variety.hom = (A j).variety.hom ≫ baseOut)
    (act : ∀ j (x : (A j).points), (σ • x).toMul.left = baseIn ≫ x.toMul.left ≫ f j) :
    letI := schemePointZariski P.variety
    letI := mixedAction A P π h G
    Continuous (fun x : P.points => σ • x) := by
  letI := schemePointZariski P.variety
  letI := mixedAction A P π h G
  let T := Over.mk (P.variety.hom ≫ baseOut)
  let d : ∀ j, T ⟶ (A j).variety := fun j =>
    Over.homMk ((π j).left ≫ f j) (by rw [Category.assoc, hf, ← Category.assoc, Over.w]; rfl)
  let u : T ⟶ P.variety := Fan.IsLimit.lift h d
  have eq (x : P.points) : (σ • x).toMul.left = baseIn ≫ x.toMul.left ≫ u.left := by
    let a : fieldSource K ⟶ T := Over.homMk (baseIn ≫ x.toMul.left) (by
      change (baseIn ≫ x.toMul.left) ≫ P.variety.hom ≫ baseOut = 𝟙 _
      rw [Category.assoc, ← Category.assoc x.toMul.left, Over.w]
      change baseIn ≫ 𝟙 _ ≫ baseOut = _
      rw [Category.id_comp, hi])
    have he : (σ • x).toMul = a ≫ u := by
      apply Fan.IsLimit.hom_ext h
      intro j
      change (σ • x).toMul ≫ π j = (a ≫ u) ≫ π j
      rw [mixedAction_proj A P π h G σ x j, Category.assoc,
        show u ≫ π j = d j from Fan.IsLimit.fac h d j]
      apply Over.OverMorphism.ext
      rw [act]
      change baseIn ≫ (x.toMul.left ≫ (π j).left) ≫ f j =
        (baseIn ≫ x.toMul.left) ≫ (π j).left ≫ f j
      simp only [Category.assoc]
    rw [he]
    exact Category.assoc _ _ _
  let s : P.points → P.variety.left := fun x => pointSupport P.variety x.toMul
  have hs : Topology.IsInducing s := ⟨rfl⟩
  apply hs.continuous_iff.mpr
  have he : s ∘ (fun x : P.points => σ • x) = u.left ∘ s := by
    funext x
    change (σ • x).toMul.left (⊥ : PrimeSpectrum K) =
      u.left (x.toMul.left (⊥ : PrimeSpectrum K))
    rw [eq]
    exact congrArg (fun z => u.left (x.toMul.left z))
      (Subsingleton.elim (baseIn (⊥ : PrimeSpectrum K)) (⊥ : PrimeSpectrum K))
  rw [he]
  exact u.left.continuous.comp hs.continuous

set_option maxHeartbeats 1800000 in
theorem mixedAction_base_continuous [CharZero K]
    [∀ j, DistribMulAction (K ≃ₐ[ℚ] K) (A j).points]
    (B : J → AbelianVariety ℚ)
    (e : ∀ j, (A j).variety.left ≅ pullback (B j).variety.hom (fieldSpecMap ℚ K))
    (he : ∀ j, (e j).hom ≫ pullback.snd _ _ = (A j).variety.hom)
    (act : ∀ j (σ : K ≃ₐ[ℚ] K) (x : (A j).points),
      powerBasePoint (B j) K (A j) (e j) (he j) (σ • x) =
        σ • powerBasePoint (B j) K (A j) (e j) (he j) x) :
    letI := schemePointZariski P.variety
    letI := mixedAction A P π h (K ≃ₐ[ℚ] K)
    ∀ σ : K ≃ₐ[ℚ] K, Continuous (fun t : P.points => σ • t) := by
  intro σ
  refine mixedAction_continuous A P π h _ σ (galoisArrow σ).left (galoisArrow σ⁻¹).left
    ?_ (fun j => (e j).hom ≫ baseGaloisMap (B j) K σ ≫ (e j).inv) ?_ ?_
  · change (galoisArrow σ ≫ galoisArrow σ⁻¹).left = _
    rw [← galoisArrow_mul, mul_inv_cancel, galoisArrow_one]
    rfl
  · intro j
    rw [← he j, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    simp only [baseGaloisMap, pullback.lift_snd, Category.assoc]
  · intro j x
    have hx := baseLift_galois (B j) K σ (powerBasePoint (B j) K (A j) (e j) (he j) x)
    rw [← act, powerBasePoint_lift, powerBasePoint_lift] at hx
    apply (cancel_mono (e j).hom).mp
    simp only [hx, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end
end Q484.Curve

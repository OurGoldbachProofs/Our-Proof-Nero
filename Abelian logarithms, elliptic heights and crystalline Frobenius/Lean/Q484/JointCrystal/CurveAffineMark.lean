import Q484.JointCrystal.CurveChartExtend
import Q484.JointCrystal.CurveMarkedChartUnits

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Q484.JointCrystal
open Q484.Geometry Q484.AddGraph Q484.Readout Q484.Local Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {K L I : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [Finite I]
    (A : AbelianVariety K)
    (B : I → Type) [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]
    (f : ∀ i, Over.mk (chartBase K (B i)) ⟶ A.variety)
    [∀ i, IsOpenImmersion (f i).left]
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (s : ∀ i, Over.mk (chartBase K (B i)) ⟶ G)
    (p : G ⟶ A.variety) [IsMonHom p]
    (hs : ∀ i, s i ≫ p = f i)

theorem curve_affine_lift {M : Type} [Field M] [Algebra K M]
    (x : Over.mk (fieldSpecMap K K) ⟶ A.variety)
    (i : I) (φ : B i →ₐ[K] M) (h : chartPull φ ≫ f i = towerArrow K K M ≫ x) :
    ∃ y : Over.mk (fieldSpecMap K K) ⟶ Over.mk (chartBase K (B i)), y ≫ f i = x := by
  have hr : Set.range x.left ⊆ Set.range (f i).left := by
    rintro _ ⟨z,rfl⟩
    refine ⟨(chartPull φ).left (⊥ : PrimeSpectrum M),?_⟩
    have he := congrArg (fun g : Over.mk (fieldSpecMap K M) ⟶ A.variety => g.left) h
    change (chartPull φ).left ≫ (f i).left = (towerArrow K K M).left ≫ x.left at he
    change ((chartPull φ).left ≫ (f i).left) (⊥ : PrimeSpectrum M) = _
    rw [he]
    change x.left ((towerArrow K K M).left (⊥ : PrimeSpectrum M)) = x.left z
    exact congrArg (fun t => x.left t) (Subsingleton.elim (α := PrimeSpectrum K) _ _)
  let z := IsOpenImmersion.lift (f i).left x.left hr
  have hz : z ≫ (f i).left = x.left := IsOpenImmersion.lift_fac _ _ _
  have hw : z ≫ (Over.mk (chartBase K (B i))).hom = (Over.mk (fieldSpecMap K K)).hom := by
    rw [← Over.w (f i), ← Category.assoc, hz, Over.w x]
  exact ⟨Over.homMk z hw, Over.OverMorphism.ext hz⟩

include hs in
theorem curve_affine_mark
    (incK : Additive Kˣ →+ fieldRows G K)
    (exactK : (mapFieldPoints (L := K) p).ker ≤ incK.range)
    (incL : Additive Lˣ →+ fieldRows G L)
    (natInc : ∀ t, towerPoints K K L G (incK t) = incL (curveUnitsHom (algebraMap K L) t))
    (m : fieldRows G K) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), v.IsMaximal →
        v.LiesOver (Ideal.span {(q : ℤ)}) →
        ∀ (M : IntermediateField K L) [NumberField M]
          (w : Ideal (𝓞 M)) [w.IsMaximal] [w.LiesOver v],
          let a := (towerPoints K K M A.variety (mapFieldPoints p m)).toMul
          ∀ (i : I) (φ : B i →ₐ[K] M), chartPull φ ≫ f i = a →
          ∃ t : Additive (Localization.AtPrime w)ˣ,
            towerPoints K K L G m = towerPoints K M L G
              (Additive.ofMul (chartPull φ ≫ s i)) +
              incL (curveUnitsHom ((algebraMap M L).comp (curveFrameInclusion w).toRingHom) t) := by
  classical
  let x := (mapFieldPoints (L := K) p m).toMul
  let J := {i : I // ∃ y : Over.mk (fieldSpecMap K K) ⟶ Over.mk (chartBase K (B i)), y ≫ f i = x}
  let y := fun j : J => Classical.choose j.property
  have hy (j : J) : y j ≫ f j.val = x := Classical.choose_spec j.property
  let lift : J → fieldRows G K := fun j => Additive.ofMul (y j ≫ s j.val)
  have proj : ∀ j, mapFieldPoints p (lift j) = mapFieldPoints p m := by
    intro j
    change Additive.ofMul ((y j ≫ s j.val) ≫ p) = Additive.ofMul x
    rw [Category.assoc,hs,hy]
  obtain ⟨S,hS,good⟩ := curve_marked_chart_units (mapFieldPoints p) incK exactK incL
    (towerPoints K K L G) natInc m lift proj
  refine ⟨S,hS,?_⟩
  intro q hq hn v hv hvq M nM w hw hwv a i φ h
  let j : J := ⟨i,curve_affine_lift A B f (M := M) x i φ h⟩
  have he : towerArrow K K M ≫ y j = chartPull φ := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (f i).left).mp
    have hh : (towerArrow K K M ≫ y j) ≫ f i = chartPull φ ≫ f i := by
      rw [Category.assoc,show y j ≫ f i = x from hy j]
      exact h.symm
    exact congrArg (fun g : Over.mk (fieldSpecMap K M) ⟶ A.variety => g.left) hh
  obtain ⟨t,ht⟩ := good q hq hn v hv hvq M w j
  refine ⟨t,ht.trans ?_⟩
  apply congrArg (fun z => z + _)
  have comp : towerArrow K M L ≫ towerArrow K K M = towerArrow K K L := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K M)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext z
    exact (IsScalarTower.algebraMap_apply K M L z).symm
  change Additive.ofMul (towerArrow K K L ≫ y j ≫ s i) =
    Additive.ofMul (towerArrow K M L ≫ chartPull φ ≫ s i)
  rw [← comp,Category.assoc,← Category.assoc (towerArrow K K M),he]

end Q484.JointCrystal


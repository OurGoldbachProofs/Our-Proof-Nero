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
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (s : ∀ i, chartObj A e (fun _ => i) 0 ⟶ G)
    (p : G ⟶ A.variety) [IsMonHom p]
    (hs : ∀ i, s i ≫ p = chartMap A e (fun _ => i) 0)

include hs in
theorem curve_standard_mark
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
          ∀ (i : I) (h : a.left (⊥ : PrimeSpectrum M) ∈ e ⁻¹ᵁ U K i),
          ∃ t : Additive (Localization.AtPrime w)ˣ,
            towerPoints K K L G m = towerPoints K M L G
              (Additive.ofMul (chartPull (ambientEval _ a h) ≫ s i)) +
              incL (curveUnitsHom ((algebraMap M L).comp (curveFrameInclusion w).toRingHom) t) := by
  let x := (mapFieldPoints (L := K) p m).toMul
  let J := {i : I // x.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K i}
  let lift : J → fieldRows G K := fun j =>
    Additive.ofMul (chartPull (ambientEval _ x j.property) ≫ s j.val)
  have proj : ∀ j, mapFieldPoints p (lift j) = mapFieldPoints p m := by
    intro j
    change Additive.ofMul ((chartPull (ambientEval _ x j.property) ≫ s j.val) ≫ p) = Additive.ofMul x
    rw [Category.assoc,hs]
    exact congrArg Additive.ofMul (pointValues_chart A e (fun _ => j.val) (fun _ => x)
      (fun _ => j.property) 0)
  obtain ⟨S,hS,good⟩ := curve_marked_chart_units (mapFieldPoints p) incK exactK incL
    (towerPoints K K L G) natInc m lift proj
  refine ⟨S,hS,?_⟩
  intro q hq hn v hv hvq M nM w hw hwv a i h
  let j : J := ⟨i,(curve_chart_mem_iff A e i x (towerArrow K K M)).mp h⟩
  obtain ⟨t,ht⟩ := good q hq hn v hv hvq M w j
  refine ⟨t,ht.trans ?_⟩
  apply congrArg (fun y => y + _)
  have comp : towerArrow K M L ≫ towerArrow K K M = towerArrow K K L := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K M)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext z
    exact (IsScalarTower.algebraMap_apply K M L z).symm
  change Additive.ofMul (towerArrow K K L ≫ chartPull (ambientEval _ x j.property) ≫ s i) =
    Additive.ofMul (towerArrow K M L ≫ chartPull (ambientEval _ a h) ≫ s i)
  rw [← comp,Category.assoc,curve_chart_extend A e i (s i) x j.property (towerArrow K K M) h]
  rfl

end Q484.JointCrystal

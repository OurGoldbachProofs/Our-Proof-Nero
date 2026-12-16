import Q484.Geometry.LocalAffine
import Q484.Geometry.AffineEval
import Q484.Geometry.AmbientGroup
import Q484.Geometry.Trivial

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology Q484.Geometry
open scoped CategoryTheory.MonObj
attribute [local instance] fieldPointTopology sectionAlgebra

theorem arc_field_continuous {F L : Type} [Field F] [NontriviallyNormedField L]
    [Algebra F L] {X : Over (Spec (.of F))}
    (U : X.left.Opens) (hU : IsAffineOpen U)
    (v : L → (Over.mk (fieldSpecMap F L) ⟶ X))
    (hv : ∀ z, (v z).left (⊥ : PrimeSpectrum L) ∈ U)
    (ha : ∀ a, AnalyticAt L (fun z => sectionValue U a (v z).left (hv z)) 0) :
    ContinuousAt v 0 := by
  classical
  let ev : L → Γ(X.left,U) →+* L := fun z => (ambientEval U (v z) (hv z)).toRingHom
  have he (z : L) : Spec.map (CommRingCat.ofHom (ev z)) ≫ hU.fromSpec = (v z).left :=
    ambientEval_fromSpec U (v z) (hv z) hU
  have hc (a : Γ(X.left,U)) : ContinuousAt (fun z => ev z a) 0 := (ha a).continuousAt
  unfold ContinuousAt fieldPointTopology
  apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
  rintro W ⟨T, s, V, hV, rfl⟩ ⟨hx,hval⟩
  let g : L → L := fun z => if hz : (v z).left (⊥ : PrimeSpectrum L) ∈ T
    then sectionValue T s (v z).left hz else 0
  have hg : ∀ᶠ z in 𝓝 (0 : L), ∀ hz,
      g z = sectionValue T s (Spec.map (CommRingCat.ofHom (ev z)) ≫ hU.fromSpec) hz := by
    filter_upwards with z
    rw [he z]
    intro hy
    exact dite_eq_left hy
  have h0 : (Spec.map (CommRingCat.ofHom (ev 0)) ≫ hU.fromSpec) (⊥ : PrimeSpectrum L) ∈ T := by
    rw [he 0]
    exact hx
  obtain ⟨hcont,hu⟩ := continuousPull hU.fromSpec T s ev 0 hc h0 g hg
  have hmem : g 0 ∈ V := by
    unfold g
    rw [dite_eq_left hx]
    exact hval
  filter_upwards [hu,hcont.eventually (hV.mem_nhds hmem)] with z hy hw
  rw [he z] at hy
  unfold g at hw
  rw [dite_eq_left hy] at hw
  exact ⟨hy,hw⟩

attribute [local instance] VectorExtension.ambientTopology

theorem arc_field_sub_tendsto {F L : Type} [Field F] [NontriviallyNormedField L]
    [Algebra F L] {X : Over (Spec (.of F))}
    (U : X.left.Opens) (hU : IsAffineOpen U)
    (v : L → (Over.mk (fieldSpecMap F L) ⟶ X))
    (hv : ∀ z, (v z).left (⊥ : PrimeSpectrum L) ∈ U)
    (ha : ∀ a, AnalyticAt L (fun z => sectionValue U a (v z).left (hv z)) 0)
    (A : AbelianVariety F) (morph : X ⟶ A.variety) :
    let y : L → A.trivialExtension.ambientPoints L := fun z => Additive.ofMul (v z ≫ morph)
    Tendsto (fun z => y z - y 0) (𝓝 0) (@nhds _ (A.trivialExtension.ambientTopology (L := L)) 0) := by
  intro y
  haveI : IsTopologicalAddGroup (A.trivialExtension.ambientPoints L) :=
    VectorExtension.ambientTopologicalAddGroup L A.trivialExtension
  have hy : ContinuousAt y 0 :=
    (fieldPoint_map_continuous L morph).continuousAt.comp (arc_field_continuous U hU v hv ha)
  simpa only [sub_self] using hy.tendsto.sub (tendsto_const_nhds (x := y 0))

end Q484.Curve

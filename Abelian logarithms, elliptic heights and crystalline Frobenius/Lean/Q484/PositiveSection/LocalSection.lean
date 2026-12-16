import Q484.PositiveSection.Translated
import Q484.PositiveSection.Holomorphic
import Q484.Geometry.KernelAnalytic

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical TensorProduct
namespace Q484.PositiveSection
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Arch Q484.Local
attribute [local instance] fieldPointTopology VectorExtension.ambientTopology
variable {K B : Type} [Field K] [Algebra K ℂ] [CommRing B] [Algebra K B] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

theorem local_section_character_analytic (hexp : complexExponential E exp)
    (onto : Function.Surjective exp)
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (s : specFamilySource K B ⟶ E.total)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W → B →ₐ[K] ℂ)
    (ha : ∀ b, AnalyticAt ℂ (fun z => φ z b) 0) (m : Fin n → ℤ) :
    AnalyticAt ℂ (fun z => character e exp m (Additive.ofMul (specFamily (φ z) ≫ s))) 0 := by
  let p := fun z => (Additive.ofMul (specFamily (φ z) ≫ s) : E.ambientPoints ℂ)
  have hp : ContinuousAt p 0 := by
    unfold ContinuousAt VectorExtension.ambientTopology fieldPointTopology
    apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
    rintro _ ⟨U,a,V,hV,rfl⟩ ⟨h0,hv⟩
    let g : W → ℂ := fun z => if hz : (p z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U
      then sectionValue U a (p z).toMul.left hz else 0
    have hg : ∀ᶠ z in 𝓝 (0 : W), ∀ hz,
        g z = sectionValue U a (Spec.map (CommRingCat.ofHom (φ z).toRingHom) ≫ s.left) hz := by
      exact Eventually.of_forall fun z hz => dite_eq_left hz
    obtain ⟨hc,hu⟩ := continuousPull s.left U a (fun z => (φ z).toRingHom) 0
      (fun b => (ha b).continuousAt) h0 g hg
    have hmem : g 0 ∈ V := by
      rw [hg.self_of_nhds h0]
      exact hv
    filter_upwards [hu,hc.eventually (hV.mem_nhds hmem),hg] with z hz hvz he
    exact ⟨hz, (he hz) ▸ hvz⟩
  refine extension_analytic hexp onto C good e ker p 0 hp ?_ m
  obtain ⟨f,hf⟩ := translated_section E s (p 0)
  let ev := fun z => (chartEval (φ z)).toRingHom
  have he (z) : Spec.map (CommRingCat.ofHom (ev z)) ≫ f = (p z - p 0).toMul.left := hf (φ z)
  have ho : (Spec.map (CommRingCat.ofHom (ev 0)) ≫ f) (⊥ : PrimeSpectrum ℂ) ∈ C.U := by
    rw [he, sub_self]
    exact (E.ambientSection_mem ℂ C.U C.he).self_of_nhds
  apply analyticAtFinPi
  intro i
  refine analyticPull f C.U (C.coord i) ev (tensor_analytic φ ha) ho
    (fun z => E.ambientCoord C (p z - p 0) i) ?_
  intro z
  rw [he]
  intro hz
  unfold VectorExtension.ambientCoord
  split
  · rfl
  · contradiction
end Q484.PositiveSection




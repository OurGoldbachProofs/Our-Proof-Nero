import Q484.AddGraph.Points

open CategoryTheory AlgebraicGeometry
namespace Q484.JointCrystal
open Q484.Geometry Q484.AddGraph Q484.Local Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {K I F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (i : I) {G : Over (Spec (.of K))}
    (s : chartObj A e (fun _ => i) 0 ⟶ G)
    (x : Over.mk (fieldSpecMap K F) ⟶ A.variety)
    (hx : x.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i)
    (u : Over.mk (fieldSpecMap K E) ⟶ Over.mk (fieldSpecMap K F))

theorem curve_chart_mem_iff :
    (u ≫ x).left (⊥ : PrimeSpectrum E) ∈ e ⁻¹ᵁ U K i ↔
      x.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i := by
  change x.left (u.left (⊥ : PrimeSpectrum E)) ∈ _ ↔ _
  rw [show u.left (⊥ : PrimeSpectrum E) = (⊥ : PrimeSpectrum F) from
    Subsingleton.elim (α := PrimeSpectrum F) _ _]

theorem curve_chart_extend
    (hy : (u ≫ x).left (⊥ : PrimeSpectrum E) ∈ e ⁻¹ᵁ U K i) :
    u ≫ chartPull (ambientEval _ x hx) ≫ s =
      chartPull (ambientEval _ (u ≫ x) hy) ≫ s := by
  rw [← Category.assoc]
  apply congrArg (fun z => z ≫ s)
  apply Over.OverMorphism.ext
  let hU := (affine_U K i).preimage e
  apply (cancel_mono hU.fromSpec).mp
  change (u.left ≫ Spec.map (CommRingCat.ofHom (ambientEval _ x hx).toRingHom)) ≫
    hU.fromSpec = Spec.map (CommRingCat.ofHom (ambientEval _ (u ≫ x) hy).toRingHom) ≫ hU.fromSpec
  rw [Category.assoc,ambientEval_fromSpec,ambientEval_fromSpec]
  rfl

end Q484.JointCrystal

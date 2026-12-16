import Q484.Curve.CurveAnalyticMap
import Q484.Curve.CurvePairData
import Q484.Curve.ArcFieldContinuous
import Q484.Curve.AmbientLogGerm

namespace Q484.Curve
open Filter Topology CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped TensorProduct Classical CategoryTheory.MonObj
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {k L : Type} [Field k] [NontriviallyNormedField L] [Algebra k L]
  (X : Over (Spec (.of k))) (U : X.left.Opens) (hU : IsAffineOpen U)
  (x : L → (Over.mk (fieldSpecMap k L) ⟶ X))
  (hx : ∀ z, (x z).left (⊥ : PrimeSpectrum L) ∈ U)
  (ha : ∀ a, AnalyticAt L (fun z => sectionValue U a (x z).left (hx z)) 0)
  (A : AbelianVariety k) (f : X ⟶ A.variety) {n : ℕ} (chart : A.parameters (Fin n))

include hU hx ha in
theorem stollArcCoord :
    let y : L → A.trivialExtension.ambientPoints L := fun z => Additive.ofMul (x z ≫ f)
    AnalyticAt L (fun z => A.trivialExtension.ambientCoord chart (y z - y 0)) 0 := by
  intro y
  obtain ⟨Z,π₁,π₂,diff,Δ,pairMap,_,_,_,hdiff,_⟩ := curvePairGlobal X U hU x hx A f
  let e := fun z => ambientEval U (x z) (hx z)
  let ev := fun w => Algebra.TensorProduct.lift (e w) (e 0) (fun _ _ => Commute.all _ _)
  have han (a) : AnalyticAt L (fun z => ev z a) 0 := by
    induction a using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [ev,Algebra.TensorProduct.lift_tmul]
      exact (ha a).mul (analyticAt_const (v := e 0 b))
    | add a b h₁ h₂ => simp only [map_add]; exact h₁.add h₂
  have he (z : L) : Spec.map (CommRingCat.ofHom (ev z).toRingHom) ≫ pairMap ≫ diff =
      (y z - y 0).toMul.left := by
    rw [← Category.assoc]
    exact hdiff z 0
  have h0 : (0 : A.trivialExtension.ambientPoints L).toMul.left (⊥ : PrimeSpectrum L) ∈ chart.U := by
    rw [← map_zero (restrictPoints A.trivialExtension.total (fieldPointArrow k L))]
    change A.origin.left (fieldSpecMap k L (⊥ : PrimeSpectrum L)) ∈ chart.U
    rw [Subsingleton.elim (fieldSpecMap k L (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum k)]
    exact chart.he
  apply analyticAtFinPi
  intro i
  refine analyticPull (pairMap ≫ diff) chart.U (chart.coord i) (fun z => (ev z).toRingHom)
    han (by rw [he,sub_self]; exact h0) _ ?_
  intro z
  rw [he]
  intro hz
  unfold VectorExtension.ambientCoord
  split
  · rfl
  · rename_i h
    exact (h hz).elim

include hU hx ha in
theorem stollArcAnalytic [CharZero L] [CompleteSpace L] (good : A.goodParameters chart)
    (ℓ : A.trivialExtension.ambientPoints L →+ (Fin n → L))
    (hℓ : AmbientLogGerm A.trivialExtension chart ℓ) :
    let y : L → A.trivialExtension.ambientPoints L := fun z => Additive.ofMul (x z ≫ f)
    let g := fun z => ℓ (y z - y 0)
    AnalyticAt L g 0 ∧ ∀ᶠ z in 𝓝 0,
      HasDerivAt (fun w => A.trivialExtension.ambientCoord chart (y w - y z)) (deriv g z) z := by
  intro y g
  obtain ⟨exp,w,_,_,hae,hd,_,hw,_,hleft,_,hlog⟩ := hℓ
  have hc : Tendsto (fun z => y z - y 0) (𝓝 0)
      (@nhds _ (A.trivialExtension.ambientTopology (L := L)) 0) :=
    arc_field_sub_tendsto U hU x hx ha A f
  have hy : AnalyticAt L (fun z => A.trivialExtension.ambientCoord chart (y z - y 0)) 0 :=
    stollArcCoord X U hU x hx ha A f chart
  have hz : A.trivialExtension.ambientCoord chart (0 : A.trivialExtension.ambientPoints L) = 0 := by
    rw [← map_zero (restrictPoints A.trivialExtension.total (fieldPointArrow k L)),
      VectorExtension.ambientCoord_extend]
    funext j
    rw [VectorExtension.parameterValues, dite_eq_left chart.he]
    exact (congrArg (algebraMap k L) (good.1 j)).trans (map_zero _)
  have eq : g =ᶠ[𝓝 0] w ∘ (fun z => A.trivialExtension.ambientCoord chart (y z - y 0)) :=
    hc.eventually hlog
  have hg : AnalyticAt L g 0 :=
    (hw.comp_of_eq hy (by rw [sub_self,hz])).congr eq.symm
  refine ⟨hg,translated_exp_deriv exp _ hae hd y g hg (by simp [g]) ?_⟩
  filter_upwards [hc.eventually hlog,hc.eventually hleft] with z h₁ h₂
  exact (congrArg exp h₁).trans h₂

end Q484.Curve

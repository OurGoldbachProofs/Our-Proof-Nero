import Q484.Curve.DiagonalContinuity
import Q484.Local.AnalyticPi
import Q484.Local.AnalyticPull
import Q484.Geometry.AmbientCoord
import Q484.Geometry.Trivial

namespace Q484.Curve
open Filter Topology CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped TensorProduct Classical CategoryTheory.MonObj
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option maxHeartbeats 2000000
variable {F L : Type} [Field F] [NontriviallyNormedField L] [Algebra F L]

private theorem affineCurveAnalytic {R : Type} [CommRing R] {A : AbelianVariety F}
    (Y : VectorExtension A) {d : ℕ} (C : Y.parameters (Fin d))
    (p : L → Y.ambientPoints L) (hp : p 0 = 0)
    (f : Spec (.of R) ⟶ Y.total.left) (ev : L → R →+* L)
    (ha : ∀ a, AnalyticAt L (fun z => ev z a) 0)
    (he : ∀ z, Spec.map (CommRingCat.ofHom (ev z)) ≫ f = (p z).toMul.left) :
    Tendsto p (𝓝 0) (𝓝 0) ∧ AnalyticAt L (fun z => Y.ambientCoord C (p z)) 0 := by
  constructor
  · rw [← hp]
    unfold VectorExtension.ambientTopology fieldPointTopology
    apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
    rintro _ ⟨U,s,V,hV,rfl⟩ ⟨hx,hval⟩
    let g : L → L := fun z => if hz : (p z).toMul.left (⊥ : PrimeSpectrum L) ∈ U
      then sectionValue U s (p z).toMul.left hz else 0
    have hg : ∀ z, ∀ hz, g z = sectionValue U s (Spec.map (CommRingCat.ofHom (ev z)) ≫ f) hz := by
      intro z
      rw [he]
      exact fun hz => dite_eq_left hz
    obtain ⟨hc,hu⟩ := continuousPull f U s ev 0 (fun a => (ha a).continuousAt)
      (by rw [he]; exact hx) g (Eventually.of_forall hg)
    have hx' : (p 0).toMul.left (⊥ : PrimeSpectrum L) ∈ U := hx
    have h0 : g 0 ∈ V := by unfold g; rw [dite_eq_left hx']; exact hval
    filter_upwards [hu,hc.eventually (hV.mem_nhds h0)] with z hz hv
    rw [he] at hz
    unfold g at hv
    rw [dite_eq_left hz] at hv
    exact ⟨hz,hv⟩
  · have h0 : (0 : Y.ambientPoints L).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U := by
      rw [← map_zero (restrictPoints Y.total (fieldPointArrow F L))]
      change (0 : Y.points).toMul.left (fieldSpecMap F L (⊥ : PrimeSpectrum L)) ∈ C.U
      rw [Subsingleton.elim (fieldSpecMap F L (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum F)]
      exact C.he
    apply analyticAtFinPi
    intro i
    refine analyticPull f C.U (C.coord i) ev ha (by rw [he,hp]; exact h0) _ ?_
    intro z
    rw [he]
    intro hz
    rw [VectorExtension.ambientCoord,dite_eq_left hz]
    rfl

theorem curveAnalyticMap (X : Over (Spec (.of F))) (U : X.left.Opens)
    (x : L → (Over.mk (fieldSpecMap F L) ⟶ X))
    (hx : ∀ z, (x z).left (⊥ : PrimeSpectrum L) ∈ U)
    (S : Finset Γ(X.left, U)) (hs : Algebra.adjoin F (S : Set Γ(X.left, U)) = ⊤)
    (hS : ∀ a ∈ S, AnalyticAt L (fun z => sectionValue U a (x z).left (hx z)) 0)
    (A₀ : AbelianVariety F) {g : ℕ} (C₀ : A₀.parameters (Fin g))
    (y : L → A₀.trivialExtension.ambientPoints L)
    (Z : Scheme.{0}) (diff : Z ⟶ A₀.trivialExtension.total.left)
    (pairMap : Spec (.of (Γ(X.left, U) ⊗[F] Γ(X.left, U))) ⟶ Z)
    (pair : L → L → (Spec (.of L) ⟶ Z))
    (hpair : pair = diagonalPair (fun z => ambientEval U (x z) (hx z)) pairMap)
    (hdiff : ∀ w z, pair w z ≫ diff = (y w - y z).toMul.left) :
    Tendsto (fun z => y z - y 0) (𝓝 0) (@nhds _ (A₀.trivialExtension.ambientTopology (L := L)) 0) ∧
    AnalyticAt L (fun z => A₀.trivialExtension.ambientCoord C₀ (y z - y 0)) 0 := by
  let e := fun z => ambientEval U (x z) (hx z)
  have ha (a : Γ(X.left,U)) : AnalyticAt L (fun z => e z a) 0 := by
    have hm : a ∈ Algebra.adjoin F (S : Set Γ(X.left,U)) := by rw [hs]; trivial
    induction hm using Algebra.adjoin_induction with
    | mem a h => exact hS a h
    | algebraMap b => simp only [AlgHom.commutes]; exact analyticAt_const
    | add a b _ _ ha hb => simp only [map_add]; exact ha.add hb
    | mul a b _ _ ha hb => simp only [map_mul]; exact ha.mul hb
  let ev := fun w => Algebra.TensorProduct.lift (e w) (e 0) (fun _ _ => Commute.all _ _)
  have han (a) : AnalyticAt L (fun z => ev z a) 0 := by
    induction a using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [ev,Algebra.TensorProduct.lift_tmul]
      exact (ha a).mul (analyticAt_const (v := e 0 b))
    | add a b h₁ h₂ => simp only [map_add]; exact h₁.add h₂
  refine affineCurveAnalytic A₀.trivialExtension C₀ (fun z => y z - y 0) (sub_self _)
    (pairMap ≫ diff) (fun w => (ev w).toRingHom) han ?_
  intro w
  rw [← Category.assoc, ← hdiff, hpair]
  rfl

end Q484.Curve


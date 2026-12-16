import Q484.Curve.CurvePairData

namespace Q484.Curve
open Filter Topology CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open scoped TensorProduct CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {F L : Type} [Field F] [NontriviallyNormedField L] [Algebra F L]

theorem stollPointPair (X : Over (Spec (.of F))) (U : X.left.Opens) (hU : IsAffineOpen U)
    (x : L → (Over.mk (fieldSpecMap F L) ⟶ X))
    (hx : ∀ z, (x z).left (⊥ : PrimeSpectrum L) ∈ U)
    (A : AbelianVariety F) (f : X ⟶ A.variety)
    (Z : Scheme.{0}) (p q : Z ⟶ X.left) (Δ : X.left ⟶ Z)
    (hpb : IsPullback p q X.hom X.hom) (d₁ : Δ ≫ p = 𝟙 _) (d₂ : Δ ≫ q = 𝟙 _) :
    ∃ m : Spec (.of (Γ(X.left,U) ⊗[F] Γ(X.left,U))) ⟶ Z,
      let pair := diagonalPair (fun z => ambientEval U (x z) (hx z)) m
      (∀ w z, pair w z ≫ p = (x w).left) ∧
      (∀ w z, pair w z ≫ q = (x z).left) ∧
      (∀ z, pair z z = (x z).left ≫ Δ) := by
  obtain ⟨Y,u,v,_,_,m,hy,e₁,e₂,_⟩ := curvePairGlobal X U hU x hx A f
  let a := hpb.lift u v hy.w
  let pair := diagonalPair (fun z => ambientEval U (x z) (hx z)) (m ≫ a)
  have h₁ (w z) : pair w z ≫ p = (x w).left := by
    unfold pair diagonalPair a
    rw [Category.assoc,Category.assoc,hpb.lift_fst]
    exact (Category.assoc _ m u).symm.trans (e₁ w z)
  have h₂ (w z) : pair w z ≫ q = (x z).left := by
    unfold pair diagonalPair a
    rw [Category.assoc,Category.assoc,hpb.lift_snd]
    exact (Category.assoc _ m v).symm.trans (e₂ w z)
  refine ⟨m ≫ a,h₁,h₂,fun z => ?_⟩
  apply hpb.hom_ext
  · rw [Category.assoc,d₁,Category.comp_id,h₁]
  · rw [Category.assoc,d₂,Category.comp_id,h₂]

theorem stollPointPairContinuous {R : Type} [CommRing R] [Algebra F R] {Z : Scheme.{0}}
    (g : L → R →ₐ[F] L) (f : Spec (.of (R ⊗[F] R)) ⟶ Z)
    (W : Z.Opens) {d : ℕ} (r : Fin d → Γ(Z,W)) (z : L)
    (hz : ∀ a, ContinuousAt (fun w => g w a) z)
    (h : diagonalPair g f z z (⊥ : PrimeSpectrum L) ∈ W) :
    (∀ᶠ w in 𝓝 z, diagonalPair g f w z (⊥ : PrimeSpectrum L) ∈ W) ∧
    ContinuousAt (fun w i => diagonalValue W (r i) (diagonalPair g f w z)) z := by
  let ev := fun w => (Algebra.TensorProduct.lift (g w) (g z)
    (fun _ _ => Commute.all _ _)).toRingHom
  have he (a) : ContinuousAt (fun w => ev w a) z :=
    continuousAt_tensor_lift z g (fun _ => g z) hz (fun _ => continuousAt_const) a
  have hp (s : Γ(Z, W)) := continuousPull f W s ev z he h
    (fun w => diagonalValue W s (diagonalPair g f w z))
    (Eventually.of_forall fun _ hw => dite_eq_left hw)
  exact ⟨(hp 0).2, continuousAt_pi.mpr fun i => (hp (r i)).1⟩

end Q484.Curve

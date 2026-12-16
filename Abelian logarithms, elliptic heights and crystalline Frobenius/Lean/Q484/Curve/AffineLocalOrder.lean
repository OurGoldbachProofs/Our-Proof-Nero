import Q484.Curve.AffineGerm
import Q484.Curve.SeparatingTangent

namespace Q484.Curve
open Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] sectionAlgebra
variable {F K L : Type} {ι : Type*} [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 1600000 in
theorem affine_parameter_local_order [Fintype ι] [IsAlgClosed F] [CharZero K]
    (X : Over (Spec (.of F))) (U : X.left.Opens)
    [IsDomain Γ(X.left, U)] [Algebra Γ(X.left, U) K] [IsFractionRing Γ(X.left, U) K]
    [IsScalarTower F Γ(X.left, U) K]
    (x : L → (Over.mk (fieldSpecMap F L) ⟶ X))
    (hx : ∀ z, (x z).left (⊥ : PrimeSpectrum L) ∈ U)
    (h0 : ∀ a, ambientEval U (x 0) (hx 0) a = algebraMap K L (algebraMap Γ(X.left, U) K a))
    (S : Set Γ(X.left, U)) (hs : Algebra.adjoin F S = ⊤)
    (hS : ∀ a ∈ S, DifferentiableAt L (fun z => sectionValue U a (x z).left (hx z)) 0)
    (t : Γ(X.left, U))
    (ht : (fun z => sectionValue U t (x z).left (hx z)) =ᶠ[𝓝 0]
      fun z => sectionValue U t (x 0).left (hx 0) + z)
    (V : Submodule L E) (f : L → E) (hf : AnalyticAt L f 0) (hzero : f 0 ∈ V)
    (proper : V ≠ ⊤) (a r : ι → ℕ)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (generic : AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (a j) =>
      M s.1 s.2.1 s.2.2))
    (hk : Algebra.trdeg F K ≤ 1)
    (B : ι → Type*) (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (rows : ∀ y, y ∈ V ↔ ∀ j b, R j b y ∈ Submodule.span L (Set.range fun k => M j k))
    (A : ∀ j, B j → (Fin (a j) → F) →ₗ[F] K)
    (hinj : ∀ j b, Function.Injective (A j b))
    (ω : L → L) (v : L) (hn : ω 0 ≠ 0) (hω : HasDerivAt ω v 0)
    (he : ∀ j b p, (fun z => R j b (deriv f z) p) =ᶠ[𝓝 0]
      fun z => ω z * affineGermEval (fun w => ambientEval U (x w) (hx w)) z (A j b (Pi.single p 1))) :
    (ExactIntegralOrder V (localIntegralTaylor f) 1 ∨
      ExactIntegralOrder V (localIntegralTaylor f) 2) ∧
      (2 ≤ ∑ j, finrank K (curveStack (e j) (fun b p => A j b (Pi.single p 1))) *
        (a j - r j) → ExactIntegralOrder V (localIntegralTaylor f) 1) := by
  let g := fun z => ambientEval U (x z) (hx z)
  have hg : Function.Injective (g 0) := by
    intro a b hab
    change ambientEval U (x 0) (hx 0) a = ambientEval U (x 0) (hx 0) b at hab
    rw [h0,h0] at hab
    exact IsFractionRing.injective Γ(X.left, U) K ((algebraMap K L).injective hab)
  have hd := affineGerm_generators g S hs hS
  refine generic_tangent_local_order V f hf hzero proper a r e M generic hk B R rows A hinj
    (algebraMap Γ(X.left, U) K t) ω (affineGermEval g) v hn hω (affineGermEval_zero g h0)
    ?_ (affineGermEval_differentiable g hg hd) ?_ (affineGermEval_add g hg hd)
    (affineGermEval_mul g hg hd) he
  · have h := (affineGermEval_regular (K := K) g hg hd t).trans ht
    have hder : HasDerivAt (fun z => affineGermEval g z (algebraMap Γ(X.left, U) K t)) 1 0 :=
      ((hasDerivAt_id' (0 : L)).const_add (sectionValue U t (x 0).left (hx 0))).congr_of_eventuallyEq h
    rw [hder.deriv]
    exact one_ne_zero
  · intro b
    rw [IsScalarTower.algebraMap_apply F Γ(X.left, U) K]
    exact (affineGermEval_regular (K := K) g hg hd (algebraMap F Γ(X.left, U) b)).trans
      (Eventually.of_forall fun z => (g z).commutes b)

end Q484.Curve

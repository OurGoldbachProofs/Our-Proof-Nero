import Q484.Curve.TranscendentalOrder
import Q484.Curve.IntegralRows

namespace Q484.Curve
open scoped CategoryTheory.MonObj
attribute [local instance] Q484.Geometry.VectorExtension.ambientTopology
open Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] sectionAlgebra
variable {F K L : Type} {Idx : Type*} [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 2500000 in
theorem ambient_integral_local_order [Fintype Idx] [IsAlgClosed F] [CharZero K]
    (X : Over (Spec (.of F))) (U : X.left.Opens)
    [IsDomain Γ(X.left, U)] [Algebra Γ(X.left, U) K] [IsFractionRing Γ(X.left, U) K]
    [IsScalarTower F Γ(X.left, U) K]
    (x : L → (Over.mk (fieldSpecMap F L) ⟶ X))
    (hx : ∀ z, (x z).left (⊥ : PrimeSpectrum L) ∈ U)
    (s : Γ(X.left, U)) (hs0 : Transcendental F (sectionValue U s (x 0).left (hx 0)))
    (S : Set Γ(X.left, U)) (hs : Algebra.adjoin F S = ⊤)
    (hS : ∀ a ∈ S, DifferentiableAt L (fun z => sectionValue U a (x z).left (hx z)) 0)
    (t : Γ(X.left, U))
    (ht : (fun z => sectionValue U t (x z).left (hx z)) =ᶠ[𝓝 0]
      fun z => sectionValue U t (x 0).left (hx 0) + z)
    {J : AbelianVariety F} (Y : VectorExtension J) {d : ℕ} (C : Y.parameters (Fin d))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good : Y.goodParameters C)
    (log : Y.points →+ (Fin d → L)) (hnorm : Y.normalizedLog p C log)
    (y : L → Y.ambientPoints L)
    (hc : Tendsto (fun z => y z - y 0) (𝓝 0) (𝓝 0))
    (hy : AnalyticAt L (fun z => Y.ambientCoord C (y z - y 0)) 0)
    (T : (Fin d → L) →L[L] E) (V : Submodule L E) (c : E) (hzero : c ∈ V)
    (proper : V ≠ ⊤) (a r : Idx → ℕ)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (generic : AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (a j) =>
      M s.1 s.2.1 s.2.2))
    (hk : Algebra.trdeg F K ≤ 1)
    (B : Idx → Type*) (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (rows : ∀ y, y ∈ V ↔ ∀ j b, R j b y ∈ Submodule.span L (Set.range fun k => M j k))
    (A : ∀ j, B j → (Fin (a j) → F) →ₗ[F] K)
    (hinj : ∀ j b, Function.Injective (A j b))
    (ω : L → L) (v : L) (hn : ω 0 ≠ 0) (hω : HasDerivAt ω v 0)
    (tangent : L → Fin d → L)
    (hd : ∀ᶠ z in 𝓝 0, HasDerivAt (fun w => Y.ambientCoord C (y w - y z))
      (ω z • tangent z) z)
    (hform : ∀ j b p, (fun z => R j b (T (tangent z)) p) =ᶠ[𝓝 0]
      fun z => affineGermEval (fun w => ambientEval U (x w) (hx w)) z (A j b (Pi.single p 1))) :
    ∃ f : L → E, AnalyticAt L f 0 ∧ f 0 = c ∧
      (ambientLogPrimitive Y C y T.toLinearMap c f ∧
      (∀ᶠ z in 𝓝 0, ∀ w, restrictPoints Y.total (fieldPointArrow F L) w = y z - y 0 →
        f z = c + T (log w))) ∧
    (ExactIntegralOrder V (localIntegralTaylor f) 1 ∨
      ExactIntegralOrder V (localIntegralTaylor f) 2) ∧
      (2 ≤ ∑ j, finrank K (curveStack (e j) (fun b p => A j b (Pi.single p 1))) *
        (a j - r j) → ExactIntegralOrder V (localIntegralTaylor f) 1) := by
  obtain ⟨f,hf,hf0,hcompat,he⟩ := integral_rows Y C p good log hnorm y hc hy T c
    tangent ω hd a B R (affineGermEval (fun w => ambientEval U (x w) (hx w)))
    (fun j b k => A j b (Pi.single k 1)) hform
  refine ⟨f,hf,hf0,hcompat,?_⟩
  exact transcendental_parameter_local_order X U x hx s hs0 S hs hS t ht V f hf
    (hf0.symm ▸ hzero) proper a r e M generic hk B R rows A hinj ω v hn hω he

end Q484.Curve


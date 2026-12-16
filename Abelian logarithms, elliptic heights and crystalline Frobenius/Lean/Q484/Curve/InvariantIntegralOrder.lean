import Q484.Curve.ProjectedIntegralOrder
import Q484.Curve.InvariantStacked
namespace Q484.Curve
open scoped TensorProduct CategoryTheory.MonObj
attribute [local instance] Q484.Geometry.VectorExtension.ambientTopology
open Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] sectionAlgebra
variable {F K L : Type}  [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] 
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 2600000 in
theorem invariant_integral_order [Algebra ℚ L] [IsAlgClosed F] [CharZero K]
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
    {G : Type*} [AddCommGroup G]
    {I : Type*} [Fintype I] (m n d e : I → ℕ) (σ : I → Type*) [∀ i, Fintype (σ i)]
    {D M : I → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra ℚ (D i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)] [∀ i, Module (D i) (M i)]
    [∀ i, IsScalarTower ℚ (D i) (M i)]
    (P : ∀ i, Basis (Fin (m i)) (D i) (M i))
    (W : ∀ i, (L ⊗[ℚ] D i) ≃ₐ[L] (σ i → Matrix (Fin (n i)) (Fin (n i)) L))
    (H : (ℚ ⊗[ℤ] G) ≃ₗ[ℚ] (∀ i, Fin (e i) → M i))
    (a : (Σ i, σ i) → ℕ)
    (log : G → E)
    (localLog : ∀ i, M i →+ (Fin (d i) → L))
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (Jtan : E ≃ₗ[L] (∀ i, Fin (e i) → Fin (d i) → L))
    (natural : ∀ x i c, Jtan (log x) i c = localLog i (H ((1 : ℚ) ⊗ₜ[ℤ] x) i c))
    (equiv : ∀ j r x, stackedFactorLog n d σ a T localLog j (r • x) =
      W j.1 ((1 : L) ⊗ₜ[ℚ] r) j.2 * stackedFactorLog n d σ a T localLog j x)
    (re : ∀ j : Σ i, σ i, (Fin (min (m j.1*n j.1) (a j)) ⊕
      Fin (a j - min (m j.1*n j.1) (a j))) ≃ Fin (a j))
    (joint : AlgebraicIndependent F (fun z : Σ i, Fin (m i) × Fin (d i) =>
      localLog z.1 (P z.1 z.2.1) z.2.2))
    {J : AbelianVariety F} (Y : VectorExtension J) {d₀ : ℕ} (C : Y.parameters (Fin d₀))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good : Y.goodParameters C)
    (localIntegral : Y.points →+ (Fin d₀ → L)) (hnorm : Y.normalizedLog p C localIntegral)
    (y : L → Y.ambientPoints L)
    (hc : Tendsto (fun z => y z - y 0) (𝓝 0) (𝓝 0))
    (hy : AnalyticAt L (fun z => Y.ambientCoord C (y z - y 0)) 0)
    (changeBasis : (Fin d₀ → L) →L[L] E) (c : E) (hzero : c ∈ Submodule.span L (Set.range log))
    (proper : Submodule.span L (Set.range log) ≠ ⊤)
    (hk : Algebra.trdeg F K ≤ 1)
    {V : Type*} [AddCommGroup V] [Module F V]
    (Jbase : V ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F))
    (δ : Derivation F K K) (u : K) (hu : δ u = 1)
    (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    (hpull : Function.Injective pull)
    (ω : L → L) (v : L) (hn : ω 0 ≠ 0) (hω : HasDerivAt ω v 0)
    (tangent : L → Fin d₀ → L)
    (hd : ∀ᶠ z in 𝓝 0, HasDerivAt (fun w => Y.ambientCoord C (y w - y z))
      (ω z • tangent z) z)
    (hform : ∀ j b p, (fun z => stackedProjection n d e σ a T Jtan j b (changeBasis (tangent z)) p) =ᶠ[𝓝 0]
      fun z => affineGermEval (fun w => ambientEval U (x w) (hx w)) z (pull ((LinearMap.proj p).comp (stackedProjection n d e σ a T Jbase j b)) δ)) :
    ∃ f : L → E, AnalyticAt L f 0 ∧ f 0 = c ∧
      (ambientLogPrimitive Y C y changeBasis.toLinearMap c f ∧
      (∀ᶠ z in 𝓝 0, ∀ w, restrictPoints Y.total (fieldPointArrow F L) w = y z - y 0 →
        f z = c + changeBasis (localIntegral w))) ∧
    (ExactIntegralOrder (Submodule.span L (Set.range log)) (localIntegralTaylor f) 1 ∨
      ExactIntegralOrder (Submodule.span L (Set.range log)) (localIntegralTaylor f) 2) ∧
      (2 ≤ ∑ j, finrank K (curveStack (re j) (fun b p => pull ((LinearMap.proj p).comp (stackedProjection n d e σ a T Jbase j b)) δ)) *
        (a j - min (m j.1 * n j.1) (a j)) → ExactIntegralOrder (Submodule.span L (Set.range log)) (localIntegralTaylor f) 1) := by
  let R := stackedProjection n d e σ a T Jbase
  let A := fun j b => invariantCoefficients δ pull (R j b)
  have hinj : ∀ j b, Function.Injective (A j b) := fun j b =>
    invariantCoefficients_injective hk δ u hu pull hpull (R j b)
      (stackedProjection_surjective n d e σ a T Jbase j b)
  have hf : ∀ j b k, (fun z => stackedProjection n d e σ a T Jtan j b (changeBasis (tangent z)) k) =ᶠ[𝓝 0]
      fun z => affineGermEval (fun w => ambientEval U (x w) (hx w)) z (A j b (Pi.single k 1)) := by
    intro j b k
    simpa only [A, R, invariantCoefficients_single] using hform j b k
  have h := projected_integral_order X U x hx s hs0 S hs hS t ht m n d e σ P W H a log
    localLog T Jtan natural equiv re joint Y C p good localIntegral hnorm y hc hy changeBasis
    c hzero proper hk A hinj ω v hn hω tangent hd hf
  obtain ⟨f,ha,h0,hnorm',hord,hsharp⟩ := h
  refine ⟨f,ha,h0,hnorm',hord,fun hsum => hsharp ?_⟩
  apply le_trans hsum
  apply le_of_eq
  refine Finset.sum_congr rfl fun j _ => ?_
  have heq : (fun b p => A j b (Pi.single p 1)) =
      (fun b p => pull ((LinearMap.proj p).comp (R j b)) δ) := by
    funext b p
    exact invariantCoefficients_single δ pull (R j b) p
  rw [heq]

end Q484.Curve



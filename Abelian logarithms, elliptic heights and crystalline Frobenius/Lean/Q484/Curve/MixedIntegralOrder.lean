import Q484.Curve.MixedAffineOrder
import Q484.Curve.IntegralRows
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
theorem mixed_integral_order [Algebra ℚ L] [IsAlgClosed F] [CharZero K]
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
    (R : ∀ j : Σ i, σ i, (Fin (e j.1) × Fin (n j.1)) → E →ₗ[L] (Fin (a j) → L))
    (sep : ∀ x y, (∀ j b, R j b x = R j b y) → x = y)
    (stack : ∀ j : Σ i, σ i, Matrix (Fin (m j.1 * n j.1)) (Fin (a j)) L)
    (log : G → E)
    (q : ∀ j : Σ i, σ i, M j.1 →+ Matrix (Fin (n j.1)) (Fin (a j)) L)
    (equiv : ∀ j d x, q j (d • x) = W j.1 ((1 : L) ⊗ₜ[ℚ] d) j.2 * q j x)
    (hstack : ∀ j u v, stack j (finProdFinEquiv (u,v)) = q j (P j.1 u) v)
    (proj : ∀ x j b, R j b (log x) = q j (H ((1 : ℚ) ⊗ₜ[ℤ] x) j.1 b.1) b.2)
    (re : ∀ j : Σ i, σ i, (Fin (min (m j.1*n j.1) (a j)) ⊕
      Fin (a j - min (m j.1*n j.1) (a j))) ≃ Fin (a j))
    (localLog : ∀ i, M i →+ (Fin (d i) → L))
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (hq : ∀ j u v p, q j (P j.1 u) v p = ∑ k,
      algebraMap F L (T j.1 (Pi.single k 1) ⟨j.2,v,p⟩) * localLog j.1 (P j.1 u) k)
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
    (A : ∀ j : Σ i, σ i, (Fin (e j.1) × Fin (n j.1)) → (Fin (a j) → F) →ₗ[F] K)
    (hinj : ∀ j b, Function.Injective (A j b))
    (ω : L → L) (v : L) (hn : ω 0 ≠ 0) (hω : HasDerivAt ω v 0)
    (tangent : L → Fin d₀ → L)
    (hd : ∀ᶠ z in 𝓝 0, HasDerivAt (fun w => Y.ambientCoord C (y w - y z))
      (ω z • tangent z) z)
    (hform : ∀ j b p, (fun z => R j b (changeBasis (tangent z)) p) =ᶠ[𝓝 0]
      fun z => affineGermEval (fun w => ambientEval U (x w) (hx w)) z (A j b (Pi.single p 1))) :
    ∃ f : L → E, AnalyticAt L f 0 ∧ f 0 = c ∧
      (ambientLogPrimitive Y C y changeBasis.toLinearMap c f ∧
      (∀ᶠ z in 𝓝 0, ∀ w, restrictPoints Y.total (fieldPointArrow F L) w = y z - y 0 →
        f z = c + changeBasis (localIntegral w))) ∧
    (ExactIntegralOrder (Submodule.span L (Set.range log)) (localIntegralTaylor f) 1 ∨
      ExactIntegralOrder (Submodule.span L (Set.range log)) (localIntegralTaylor f) 2) ∧
      (2 ≤ ∑ j, finrank K (curveStack (re j) (fun b p => A j b (Pi.single p 1))) *
        (a j - min (m j.1 * n j.1) (a j)) → ExactIntegralOrder (Submodule.span L (Set.range log)) (localIntegralTaylor f) 1) := by
  obtain ⟨f,hf,hf0,hcompat,he⟩ := integral_rows Y C p good localIntegral hnorm y hc hy changeBasis c
    tangent ω hd a (fun j => Fin (e j.1) × Fin (n j.1)) R
    (affineGermEval (fun w => ambientEval U (x w) (hx w)))
    (fun j b k => A j b (Pi.single k 1)) hform
  refine ⟨f,hf,hf0,hcompat,?_⟩
  exact mixed_affine_order X U x hx s hs0 S hs hS t ht m n d e σ P W H a R sep stack log q
    equiv hstack proj re localLog T hq joint f hf (hf0.symm ▸ hzero) proper hk A hinj ω v hn hω he

end Q484.Curve


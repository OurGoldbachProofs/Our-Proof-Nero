import Q484.Curve.AffineLocalOrder
import Q484.Curve.StackedRowsBasis
namespace Q484.Curve
open scoped TensorProduct
open Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] sectionAlgebra
variable {F K L : Type} {ι : Type*} [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 1600000 in
theorem affine_basis_local_order [Fintype ι] [IsAlgClosed F] [CharZero K]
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
    {G : Type*} [AddCommGroup G]
    (m n a : ι → ℕ) (B : ι → Type*)
    (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (sep : ∀ x y, (∀ j b, R j b x = R j b y) → x = y)
    (stack : ∀ j, Matrix (Fin (m j * n j)) (Fin (a j)) L)
    (log : G → E)
    (split : (L ⊗[ℤ] G) ≃ₗ[L] (∀ j, B j → Fin (m j * n j) → L))
    {D M : ι → Type*} [∀ j, DivisionRing (D j)] [∀ j, AddCommGroup (M j)] [∀ j, Module (D j) (M j)]
    (P : ∀ j, Basis (Fin (m j)) (D j) (M j))
    (ρ : ∀ j, D j →+* Matrix (Fin (n j)) (Fin (n j)) L)
    (q : ∀ j, M j →+ Matrix (Fin (n j)) (Fin (a j)) L)
    (equiv : ∀ j d x, q j (d • x) = ρ j d * q j x)
    (hsBasis : ∀ j u v, stack j (finProdFinEquiv (u,v)) = q j (P j u) v)
    (point : ∀ j, B j → G → M j) (row : ∀ j, B j → Fin (n j))
    (proj : ∀ x j b, R j b (log x) = q j (point j b x) (row j b))
    (coeff : ∀ x j b u v, split ((1 : L) ⊗ₜ[ℤ] x) j b (finProdFinEquiv (u,v)) =
        ρ j ((P j).repr (point j b x) u) (row j b) v)
    (e : ∀ j, (Fin (min (m j*n j) (a j)) ⊕ Fin (a j - min (m j*n j) (a j))) ≃ Fin (a j))
    (generic : AlgebraicIndependent F (fun s : Σ j, Fin (m j * n j) × Fin (a j) =>
      stack s.1 s.2.1 s.2.2))
    (f : L → E) (hf : AnalyticAt L f 0)
    (hzero : f 0 ∈ Submodule.span L (Set.range log))
    (proper : Submodule.span L (Set.range log) ≠ ⊤)
    (hk : Algebra.trdeg F K ≤ 1)
    (A : ∀ j, B j → (Fin (a j) → F) →ₗ[F] K)
    (hinj : ∀ j b, Function.Injective (A j b))
    (ω : L → L) (v : L) (hn : ω 0 ≠ 0) (hω : HasDerivAt ω v 0)
    (he : ∀ j b p, (fun z => R j b (deriv f z) p) =ᶠ[𝓝 0]
      fun z => ω z * affineGermEval (fun w => ambientEval U (x w) (hx w)) z (A j b (Pi.single p 1))) :
    (ExactIntegralOrder (Submodule.span L (Set.range log)) (localIntegralTaylor f) 1 ∨
      ExactIntegralOrder (Submodule.span L (Set.range log)) (localIntegralTaylor f) 2) ∧
      (2 ≤ ∑ j, finrank K (curveStack (e j) (fun b p => A j b (Pi.single p 1))) *
        (a j - min (m j * n j) (a j)) → ExactIntegralOrder (Submodule.span L (Set.range log)) (localIntegralTaylor f) 1) := by
  exact affine_parameter_local_order X U x hx h0 S hs hS t ht _ f hf hzero proper a
    (fun j => min (m j * n j) (a j)) e
    (fun j => (stack j).submatrix (Fin.castLE (min_le_left _ _)) id)
    (stackedGenericMin m n a stack generic) hk B R
    (stackedRowsBasis m n a B R sep stack log split P ρ q equiv hsBasis point row proj coeff e generic)
    A hinj ω v hn hω he

end Q484.Curve

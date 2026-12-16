import Q484.Curve.AnalyticStack
import Q484.Curve.DerivativeCompare

namespace Q484.Curve
open Module Filter Topology
universe u
variable {F ι : Type*} {K L : Type u} [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

theorem curve_order_of_parameter [Fintype ι] [IsAlgClosed F] [CharZero K]
    (V : Submodule L E) (f : L → E) (hf : AnalyticAt L f 0) (hzero : f 0 ∈ V)
    (a : ι → ℕ) (P : ∀ j, Submodule L (Fin (a j) → L))
    (r : ι → ℕ) (hr : ∀ j, finrank L (P j) = r j)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (x : (Σ j, Fin (r j) × Fin (a j - r j)) → L)
    (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (hgraph : ∀ j z, z ∈ P j → ∀ q,
      z (e j (.inr q)) = ∑ t, z (e j (.inl t)) * x ⟨j, t, q⟩)
    (B : ι → Type*) (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (hR : ∀ y ∈ V, ∀ j b, R j b y ∈ P j)
    (A : ∀ j, B j → (Fin (a j) → F) →ₗ[F] K)
    (i : ι) (hi : finrank L (P i) < a i) (b₀ : B i) (hinj : Function.Injective (A i b₀))
    (D : Derivation F K K) (t : K) (ht : D t = 1)
    (ω : L → L) (ev : L → K → L) (v : L) (hn : ω 0 ≠ 0)
    (hω : HasDerivAt ω v 0) (hev : ∀ y, ev 0 y = algebraMap K L y)
    (hw : deriv (fun z => ev z t) 0 ≠ 0)
    (hd : ∀ y, DifferentiableAt L (fun z => ev z y) 0)
    (hc : ∀ b : F, (fun z => ev z (algebraMap F K b)) =ᶠ[𝓝 0]
      fun _ => algebraMap F L b)
    (ha : ∀ x y, (fun z => ev z (x + y)) =ᶠ[𝓝 0] fun z => ev z x + ev z y)
    (hm : ∀ x y, (fun z => ev z (x * y)) =ᶠ[𝓝 0] fun z => ev z x * ev z y)
    (he : ∀ j b p, (fun z => R j b (deriv f z) p) =ᶠ[𝓝 0]
      fun z => ω z * ev z (A j b (Pi.single p 1))) :
    (ExactIntegralOrder V (localIntegralTaylor f) 1 ∨
      ExactIntegralOrder V (localIntegralTaylor f) 2) ∧
      (2 ≤ ∑ j, finrank K (curveStack (e j) (fun b p => A j b (Pi.single p 1))) *
        (a j - r j) → ExactIntegralOrder V (localIntegralTaylor f) 1) := by
  obtain ⟨δ, hδ⟩ := curve_evaluation_derivation ev hev hd hc ha hm
  have hD : D ≠ 0 := by
    intro h
    rw [h] at ht
    exact zero_ne_one ht
  rw [(hδ t).deriv] at hw
  refine curve_order_of_analytic_rows V f hf hzero a P r hr e x hx hk hgraph B R hR A
    i hi b₀ hinj D hD ω ev v (δ t) hn hw hω hev ?_ he
  intro y
  rw [← curve_derivative_compare hk D δ t ht y]
  exact hδ y

end Q484.Curve

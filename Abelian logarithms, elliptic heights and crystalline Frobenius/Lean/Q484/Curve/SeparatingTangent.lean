import Q484.Curve.GenericLocalOrder
namespace Q484.Curve
open Module Filter Topology
universe u
variable {F ι : Type*} {K L : Type u} [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

/-- Project a nonzero evaluation tangent to the curve function field
using a separating linear functional, then normalize on the parameter. -/
theorem separating_tangent (δ : Derivation F K L) (t : K) (hn : δ t ≠ 0) :
    ∃ D : Derivation F K K, D t = 1 := by
  obtain ⟨φ,hφ⟩ : ∃ φ : Module.Dual K L, φ (δ t) ≠ 0 := by
    by_contra! h
    exact hn ((Module.forall_dual_apply_eq_zero_iff K _).mp h)
  let d : Derivation F K K :=
    Derivation.mk' ((φ.restrictScalars F).comp δ.toLinearMap) (by
      intro x z
      change φ (δ (x * z)) = x • φ (δ z) + z • φ (δ x)
      rw [δ.leibniz, map_add, map_smul, map_smul])
  exact ⟨(φ (δ t))⁻¹ • d, show (φ (δ t))⁻¹ * φ (δ t) = 1 from inv_mul_cancel₀ hφ⟩

set_option maxHeartbeats 1200000 in
theorem generic_tangent_local_order [Fintype ι] [IsAlgClosed F] [CharZero K]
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
    (t : K)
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
  obtain ⟨δ,hδ⟩ := curve_evaluation_derivation ev hev hd hc ha hm
  obtain ⟨D,ht⟩ := separating_tangent δ t (by rw [← (hδ t).deriv]; exact hw)
  exact generic_matrix_local_order V f hf hzero proper a r e M generic hk B R rows A hinj
    D t ht ω ev v hn hω hev hw hd hc ha hm he

end Q484.Curve

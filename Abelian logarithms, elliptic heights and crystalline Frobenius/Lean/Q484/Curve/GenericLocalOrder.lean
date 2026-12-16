import Q484.Curve.AnalyticParameter
import Q484.Curve.StackedGraph
namespace Q484.Curve
open Module Filter Topology
universe u
variable {F ι : Type*} {K L : Type u} [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 1200000 in
theorem generic_matrix_local_order [Fintype ι] [IsAlgClosed F] [CharZero K]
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
  let P := fun j => Submodule.span L (Set.range fun k => M j k)
  have hr : ∀ j, finrank L (P j) = r j := stackedRowDimension a r e M generic
  obtain ⟨x,hx,hgraph⟩ := stackedGraph a r e M generic
  obtain ⟨y,hy⟩ : ∃ y, y ∉ V := by
    by_contra! h
    exact proper (top_unique (fun z _ => h z))
  rw [rows] at hy
  push Not at hy
  obtain ⟨i,b,hb⟩ := hy
  have hi : finrank L (P i) < a i := by
    have hne : P i ≠ ⊤ := fun eq => hb (show R i b y ∈ P i by rw [eq]; trivial)
    simpa using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  exact curve_order_of_parameter V f hf hzero a P r hr e x hx hk hgraph B R
    (fun z hz => (rows z).mp hz) A i hi b (hinj i b) D t ht ω ev v hn hω hev hw hd hc ha hm he

end Q484.Curve

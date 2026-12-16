import Q484.Geometry.Functor
import Q484.Geometry.Multiples
import Q484.Rank.Analytic

namespace Q484.Rank

open Q484.Geometry

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] {V : Type*} [AddCommGroup V] [Module ℚ V]
    (U : AddSubgroup G) (hU : IsOpen (U : Set G)) (l : U →+ V)

/-- The continuation of the chart logarithm in §3, used in §11. -/
noncomputable def compactLog : G →+ V :=
  globalLog U l (compact_positive_multiple U hU)

theorem compactLog_apply (x : U) : compactLog U hU l x = l x :=
  globalLog_apply_subgroup U l (compact_positive_multiple U hU) x

/-- Local naturality on the common domain suffices, without requiring
that the entire source chart map inside the target chart. -/
theorem compactLog_natural {H W : Type*} [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] [CompactSpace H] [AddCommGroup W] [Module ℚ W]
    (S : AddSubgroup H) (hS : IsOpen (S : Set H)) (m : S →+ W)
    (f : G →+ H) (T : V →ₗ[ℚ] W) (hf : Continuous f)
    (h : ∀ x : U, ∀ hx : f x ∈ S, m ⟨f x, hx⟩ = T (l x)) (x : G) :
    compactLog S hS m (f x) = T (compactLog U hU l x) := by
  have ho : IsOpen (↑(U ⊓ S.comap f) : Set G) := hU.inter (hS.preimage hf)
  refine log_natural_of_local _ _ f T _ (compact_positive_multiple _ ho) ?_ x
  intro y hy
  exact (compactLog_apply S hS m ⟨f y, hy.2⟩).trans
    ((h ⟨y, hy.1⟩ hy.2).trans (congrArg T (compactLog_apply U hU l ⟨y, hy.1⟩).symm))

variable [TopologicalSpace V]

theorem continuous_compactLog [IsTopologicalAddGroup V] (hl : Continuous l) :
    Continuous (compactLog U hU l) :=
  continuous_globalLog U l (compact_positive_multiple U hU) hU hl

/-- The local logarithm identifies an open subgroup of finite index with
its image. Compactness makes the inverse continuous. -/
theorem compactLog_chart [T2Space V] (hl : Continuous l) (hi : Function.Injective l) :
    U.FiniteIndex ∧ ∃ e : U ≃ₜ Set.range l, ∀ x : U, (e x : V) = compactLog U hU l x := by
  refine ⟨AddSubgroup.finiteIndex_iff_finite_quotient.mpr (U.quotient_finite_of_isOpen hU), ?_⟩
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  let e := Equiv.ofInjective l hi
  have he : Continuous e := hl.subtype_mk (fun x => Set.mem_range_self x)
  have hc : IsClosedMap e := fun _ hs => (hs.isCompact.image he).isClosed
  exact ⟨e.toHomeomorphOfContinuousClosed he hc, fun x => (compactLog_apply U hU l x).symm⟩

theorem compactLog_span (K : Type*) [NontriviallyNormedField K] [CompleteSpace K]
    [CharZero K] [Module K V] [FiniteDimensional K V] [IsTopologicalAddGroup V]
    [ContinuousSMul K V] [T2Space V] (hl : Continuous l) (Γ : AddSubgroup G) :
    Submodule.span K (compactLog U hU l '' (closure (Γ : Set G) ∩ (U : Set G))) =
      Submodule.span K (compactLog U hU l '' (Γ : Set G)) :=
  log_span_closure_inter_open K _ (continuous_compactLog U hU l hl) Γ U hU

end Q484.Rank

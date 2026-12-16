import Q484.Local.RegularInverse

open AlgebraicGeometry CategoryTheory Filter Topology Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] pointAnalyticTopology

theorem regularTransport (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] {d : ℕ}
    {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
    [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    {e : fieldSource K ⟶ A} (C : RegularChart A e (Fin d)) (he : e = 1)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    (i : H ≃+ schemePoints A (fieldSource K)) (hi : Continuous i) (hi' : Continuous i.symm)
    (t : H → Fin d → K) (ht : ∀ x hx, t (i.symm (Additive.ofMul x)) = C.evalK x hx)
    (good : (∀ j, C.evalK e C.he j = 0) ∧ Function.Bijective
      (fun D : lieSpace A e => fun j => Lie.eval A e D (C.germ j))) :
    ∃ s : (Fin d → K) → H, ContinuousAt s 0 ∧ s 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : H), s (t x) = x) ∧
      (∀ᶠ x in 𝓝 (0 : Fin d → K), t (s x) = x) ∧
      AnalyticAt K (fun z : (Fin d → K) × (Fin d → K) => t (s z.1 + s z.2)) 0 ∧
      AnalyticAt K (fun x : Fin d → K => t (-s x)) 0 := by
  obtain ⟨s, hs, hs0, hst, hts, ha, hn⟩ := regularInverse p C he ultra (t ∘ i.symm) ht good
  refine ⟨i.symm ∘ s, hi'.continuousAt.comp hs, by simp [hs0], ?_, hts, ?_, ?_⟩
  · have h : Tendsto i (𝓝 0) (𝓝 0) := by simpa only [map_zero] using hi.tendsto 0
    filter_upwards [h.eventually hst] with x hx
    simpa only [Function.comp_apply, AddEquiv.symm_apply_apply] using congrArg i.symm hx
  · simpa only [Function.comp_apply, map_add] using ha
  · simpa only [Function.comp_apply, map_neg] using hn

end Q484.Local

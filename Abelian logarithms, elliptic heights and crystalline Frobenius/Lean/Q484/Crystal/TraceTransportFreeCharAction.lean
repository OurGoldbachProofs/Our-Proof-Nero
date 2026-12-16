import Q484.Crystal.TraceTransportFreeAction
import Q484.Crystal.TraceTransportFreeChar
import Q484.Crystal.TraceTransportFrobReduction

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] [Nontrivial R] {D₀ : Ideal R}

private theorem from_nontrivial_quotient {B : Type u} [CommRing B] {I : Ideal B}
    (h : Nontrivial (B ⧸ I)) : Nontrivial B := by
  letI := h
  refine ⟨⟨0,1,fun e => (zero_ne_one : (0 : B ⧸ I) ≠ 1) ?_⟩⟩
  simpa only [map_zero,map_one] using congrArg (Ideal.Quotient.mk I) e

set_option maxHeartbeats 7000000 in
theorem trace_transport_free_char_action (A W : WeierstrassCurve.Affine R) [A.IsElliptic] [W.IsElliptic]
    (g : DividedPowers D₀) (lift : ∀ (B : Type u) [CommRing B] [Algebra R B] [Module.Free R B],
      ∃ h : DividedPowers (D₀.map (algebraMap R B)), g.IsDPMorphism h (algebraMap R B))
    {p n : ℕ} (hp : p.Prime) (hn : (p : R)^n = 0) (mem : (p : R) ∈ D₀) (r : ℕ)
    (h₁ : W.a₁-A.a₁^(p^r) ∈ D₀) (h₂ : W.a₂-A.a₂^(p^r) ∈ D₀)
    (h₃ : W.a₃-A.a₃^(p^r) ∈ D₀) (h₄ : W.a₄-A.a₄^(p^r) ∈ D₀)
    (h₆ : W.a₆-A.a₆^(p^r) ∈ D₀) :
    Nonempty (TraceFrobAction g (p^n) A W (p^r)) := by
  letI := trace_transport_curve_free_u A
  letI := trace_transport_curve_free_v A
  letI := from_nontrivial_quotient (trace_frob_reduction_u A p hp (trace_frob_nonunit hn)).1
  letI := from_nontrivial_quotient (trace_frob_reduction_v A p hp (trace_frob_nonunit hn)).1
  obtain ⟨h,_⟩ := lift A.CoordinateRing
  obtain ⟨k,_⟩ := lift (pdInfinityRing A)
  letI := trace_transport_char_of_extended A.CoordinateRing hp hn mem h
  letI := trace_transport_char_of_extended (pdInfinityRing A) hp hn mem k
  exact trace_transport_free_action_exists A W g lift hp hn r h₁ h₂ h₃ h₄ h₆

end Q484.Crystal


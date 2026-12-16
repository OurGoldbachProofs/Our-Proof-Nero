import Q484.Crystal.TraceTransportFrobSpec
import Q484.Crystal.TraceTransportFrobAll
import Q484.Crystal.TraceTransportFrobReduction

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] [Nontrivial R]

set_option maxHeartbeats 7000000 in
theorem trace_transport_action_exists (A W : WeierstrassCurve.Affine R)
    [A.IsElliptic] [W.IsElliptic] {p n : ℕ} (hp : p.Prime) (hn : (p : R)^n = 0)
    (g : DividedPowers (Ideal.span {(p : R)})) (r : ℕ)
    (h₁ : W.a₁-A.a₁^(p^r) ∈ Ideal.span {(p : R)}) (h₂ : W.a₂-A.a₂^(p^r) ∈ Ideal.span {(p : R)})
    (h₃ : W.a₃-A.a₃^(p^r) ∈ Ideal.span {(p : R)}) (h₄ : W.a₄-A.a₄^(p^r) ∈ Ideal.span {(p : R)})
    (h₆ : W.a₆-A.a₆^(p^r) ∈ Ideal.span {(p : R)}) :
    Nonempty (TraceFrobAction g (p^n) A W (p^r)) := by
  letI := (trace_frob_reduction_u A p hp (trace_frob_nonunit hn)).2
  letI := (trace_frob_reduction_v A p hp (trace_frob_nonunit hn)).2
  obtain ⟨⟨i⟩,⟨j⟩,P,l,v,_,real⟩ :=
    trace_transport_frob_all A W g (p : R) rfl hp hn r h₁ h₂ h₃ h₄ h₆
  exact ⟨⟨P,l,v,real,i,j⟩⟩

theorem trace_transport_actions {p n : ℕ} [hp : Fact p.Prime] [Algebra ℤ_[p] R]
    (hn : (p : R)^n = 0) :
    ∃ g : DividedPowers (Ideal.span {(p : R)}),
      ∀ (A W : WeierstrassCurve.Affine R) [A.IsElliptic] [W.IsElliptic] (r : ℕ),
      W.a₁-A.a₁^(p^r) ∈ Ideal.span {(p : R)} → W.a₂-A.a₂^(p^r) ∈ Ideal.span {(p : R)} →
      W.a₃-A.a₃^(p^r) ∈ Ideal.span {(p : R)} → W.a₄-A.a₄^(p^r) ∈ Ideal.span {(p : R)} →
      W.a₆-A.a₆^(p^r) ∈ Ideal.span {(p : R)} →
      Nonempty (TraceFrobAction g (p^n) A W (p^r)) := by
  have mapped : Ideal.span {(p : R)} =
      (Ideal.span {(p : ℤ_[p])}).map (algebraMap ℤ_[p] R) := by
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  obtain ⟨g,_⟩ := principalPD_exists (PadicInt.dividedPowers p) (p : ℤ_[p]) rfl
    (algebraMap ℤ_[p] R) mapped
  exact ⟨g,fun A W _ _ => trace_transport_action_exists A W hp.out hn g⟩

end Q484.Crystal


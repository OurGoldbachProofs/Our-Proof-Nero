import Q484.Crystal.TraceTransportFrobAll
import Q484.Crystal.TraceTransportFrobReduction

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] [Nontrivial R]

set_option maxHeartbeats 7000000 in
theorem trace_transport_frob_padic (A W : WeierstrassCurve.Affine R) [A.IsElliptic] [W.IsElliptic]
    {p n : ℕ} [hp : Fact p.Prime] [Algebra ℤ_[p] R] (hn : (p : R)^n = 0) (r : ℕ)
    (h₁ : W.a₁-A.a₁^(p^r) ∈ (Ideal.span {(p : R)})) (h₂ : W.a₂-A.a₂^(p^r) ∈ (Ideal.span {(p : R)}))
    (h₃ : W.a₃-A.a₃^(p^r) ∈ (Ideal.span {(p : R)})) (h₄ : W.a₄-A.a₄^(p^r) ∈ (Ideal.span {(p : R)}))
    (h₆ : W.a₆-A.a₆^(p^r) ∈ (Ideal.span {(p : R)})) :
    letI := traceTransportOverlapAlgebra A
    letI := trace_transport_overlap_tower A
    letI := traceTransportOverlapAlgebra W
    letI := trace_transport_overlap_tower W
    let L := TraceFrobAffine ((Ideal.span {(p : R)}).map (algebraMap R A.CoordinateRing))
      (W.map (algebraMap R A.CoordinateRing)) (p^r) (traceFrobX A) (traceFrobY A)
    let M := TraceFrobInfinity ((Ideal.span {(p : R)}).map (algebraMap R (pdInfinityRing A)))
      (W.map (algebraMap R (pdInfinityRing A))) (p^r) (traceFrobT A) (traceFrobZ A)
    Nonempty L ∧ Nonempty M ∧
    ∃ P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
        A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) L M (L ⊕ M),
      (∀ i, P.left.f i (traceFrobX W) = i.val.1 ∧ P.left.f i (traceFrobY W) = i.val.2) ∧
      (∀ i, P.right.f i (traceFrobT W) = i.val.1 ∧ P.right.f i (traceFrobZ W) = i.val.2) ∧
      (∀ i j k s, P.homologyMap i j = P.homologyMap k s) ∧
      ∃ g : DividedPowers (Ideal.span {(p : R)}), P.realized g (p^n) := by
  have hu := trace_frob_reduction_u A p hp.out (trace_frob_nonunit hn)
  have hv := trace_frob_reduction_v A p hp.out (trace_frob_nonunit hn)
  letI := hu.2
  letI := hv.2
  have mapped : Ideal.span {(p : R)} =
      (Ideal.span {(p : ℤ_[p])}).map (algebraMap ℤ_[p] R) := by
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  obtain ⟨g,_⟩ := principalPD_exists (PadicInt.dividedPowers p) (p : ℤ_[p]) rfl
    (algebraMap ℤ_[p] R) mapped
  obtain ⟨ne,me,P,l,r,ind,real⟩ := trace_transport_frob_all A W g (p : R) rfl hp.out hn r h₁ h₂ h₃ h₄ h₆

  exact ⟨ne,me,P,l,r,ind,g,real⟩

end Q484.Crystal

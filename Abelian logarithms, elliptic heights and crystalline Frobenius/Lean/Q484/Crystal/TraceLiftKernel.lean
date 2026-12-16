import Q484.Crystal.TraceClosedTensor
import Q484.Crystal.TraceIdempotentGroup
import Q484.Crystal.TraceIdempotentPull

namespace Q484.Crystal
open IsLocalRing
open scoped TensorProduct
set_option maxHeartbeats 1200000

theorem trace_lift_kernel (B : Type*) [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B]
    {R : Type*} [CommRing R] [Algebra B R] [Module.Finite B R] [Module.Free B R]
    (ε : R →ₐ[B] B) (S : R →ₐ[B] R) (Δ : R →ₐ[B] R ⊗[B] R)
    {k : Type*} [Field k] {D H : Type*} [CommRing D] [CommRing H]
    [Algebra k D] [Algebra k H] [Module.Finite k D]
    (η : D →ₐ[k] k) (β : D →ₐ[k] H) (hm : RingHom.ker η = (RingHom.ker η)^2)
    (o : H →ₐ[k] k) (i : D →ₐ[k] D) (j : H →ₐ[k] H)
    (d : D →ₐ[k] D ⊗[k] D) (m : H →ₐ[k] H ⊗[k] H)
    (counit : ∀ r, o (β r) = η r)
    (inv : ∀ r, j (β r) = β (i r)) (invol : ∀ r, i (i r) = r)
    (inv_unit : ∀ r, η (i r) = η r)
    (comul : ∀ r, m (β r) = Algebra.TensorProduct.map β β (d r))
    (mul_unit : ∀ r, Algebra.TensorProduct.lift η η (fun _ _ => mul_comm _ _) (d r) = η r)
    (c : k →+* B ⧸ (maximalIdeal B).map (algebraMap B B))
    (q : H ≃+* R ⧸ (maximalIdeal B).map (algebraMap B R))
    (sc : ∀ a : k, ∃ b : B, q (algebraMap k H a) = traceClosedMap B R (algebraMap B R b))
    (unitRed : ∀ y, traceClosedInduced B ε (q y) = c (o y))
    (invRed : ∀ y, traceClosedInduced B S (q y) = q (j y))
    (mulRed : ∀ y, traceClosedInduced B Δ (q y) = traceClosedTensor B q sc (m y)) :
    ∃ a : R, IsIdempotentElem a ∧ ε a = 1 ∧ S a = a ∧
      Δ a * (a ⊗ₜ[B] a) = a ⊗ₜ[B] a ∧
      ∀ (T : Type*) [CommRing T] [Algebra k T] (v : H →ₐ[k] T),
        v (q.symm (traceClosedMap B R a)) = 1 ↔ v.comp β = (Algebra.ofId k T).comp η := by
  obtain ⟨e,he,hoe,act⟩ := trace_idempotent_fiber η hm
  obtain ⟨hu,hi,hmul⟩ := trace_idempotent_pull_group η β hoe act o i j d m counit inv
    (invol e) ((inv_unit e).trans hoe) (comul e) ((mul_unit e).trans hoe)
  obtain ⟨a,⟨ha,red⟩,_⟩ := trace_idempotent_lift_free B (q (β e)) ((he.map β).map q)
  change traceClosedMap B R a = q (β e) at red
  have h₁ : traceClosedMap B B (ε a) = 1 := by rw [← traceClosedInduced_mk,red,unitRed,hu,map_one]
  have h₂ : traceClosedMap B R (S a) = traceClosedMap B R a := by rw [← traceClosedInduced_mk,red,invRed,hi]
  have h₃ : traceClosedMap B (R ⊗[B] R) (Δ a * (a ⊗ₜ[B] a)) =
      traceClosedMap B (R ⊗[B] R) (a ⊗ₜ[B] a) := by
    rw [map_mul,← traceClosedInduced_mk B Δ,red,mulRed,traceClosedTensor_red B q sc a _ red,← map_mul,hmul]
  obtain ⟨hε,hS,hΔ⟩ := trace_idempotent_group B a ha ε S Δ h₁ h₂ h₃
  refine ⟨a,ha,hε,hS,hΔ,?_⟩
  intro T _ _ v
  rw [red,q.symm_apply_apply]
  exact trace_idempotent_pull_iff η β hoe act v

end Q484.Crystal


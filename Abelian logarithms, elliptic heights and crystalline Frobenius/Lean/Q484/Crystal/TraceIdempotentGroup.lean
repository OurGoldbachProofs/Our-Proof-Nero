import Q484.Crystal.TraceIdempotentLift

namespace Q484.Crystal
open scoped TensorProduct
open IsLocalRing

variable (B : Type*) [CommRing B] [IsLocalRing B]

noncomputable abbrev traceClosedMap (R : Type*) [CommRing R] [Algebra B R] :=
  Ideal.Quotient.mk ((maximalIdeal B).map (algebraMap B R))

section
variable {R : Type*} [CommRing R] [Algebra B R] [Module.Finite B R]

theorem trace_idempotent_group (e : R) (he : IsIdempotentElem e)
    (ε : R →ₐ[B] B) (S : R →ₐ[B] R) (Δ : R →ₐ[B] R ⊗[B] R)
    (hε : traceClosedMap B B (ε e) = 1)
    (hS : traceClosedMap B R (S e) = traceClosedMap B R e)
    (hΔ : traceClosedMap B (R ⊗[B] R) (Δ e * (e ⊗ₜ[B] e)) =
      traceClosedMap B (R ⊗[B] R) (e ⊗ₜ[B] e)) :
    ε e = 1 ∧ S e = e ∧ Δ e * (e ⊗ₜ[B] e) = e ⊗ₜ[B] e := by
  have ht : IsIdempotentElem (e ⊗ₜ[B] e) := by
    rw [IsIdempotentElem, Algebra.TensorProduct.tmul_mul_tmul, he.eq]
  exact ⟨trace_idempotent_unique_finite B (he.map ε) IsIdempotentElem.one
      (hε.trans (map_one (traceClosedMap B B)).symm),
    trace_idempotent_unique_finite B (he.map S) he hS,
    trace_idempotent_unique_finite B ((he.map Δ).mul ht) ht hΔ⟩

theorem trace_idempotent_points (e : R) (he : IsIdempotentElem e)
    (ε : R →ₐ[B] B) (S : R →ₐ[B] R) (Δ : R →ₐ[B] R ⊗[B] R)
    (hε : traceClosedMap B B (ε e) = 1)
    (hS : traceClosedMap B R (S e) = traceClosedMap B R e)
    (hΔ : traceClosedMap B (R ⊗[B] R) (Δ e * (e ⊗ₜ[B] e)) =
      traceClosedMap B (R ⊗[B] R) (e ⊗ₜ[B] e))
    {T : Type*} [CommRing T] [Algebra B T] (x y : R →ₐ[B] T) (hx : x e = 1) (hy : y e = 1) :
    algebraMap B T (ε e) = 1 ∧ x (S e) = 1 ∧
      Algebra.TensorProduct.lift x y (fun _ _ => mul_comm _ _) (Δ e) = 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := trace_idempotent_group B e he ε S Δ hε hS hΔ
  refine ⟨by rw [h₁,map_one],by rw [h₂,hx],?_⟩
  let z : R ⊗[B] R →ₐ[B] T := Algebra.TensorProduct.lift x y (fun _ _ => mul_comm _ _)
  have hz : z (e ⊗ₜ[B] e) = 1 := by
    change x e * y e = 1
    rw [hx,hy,one_mul]
  have h := congrArg z h₃
  rw [map_mul,hz,mul_one] at h
  exact h

end

theorem trace_hopf_idempotent_group {R : Type*} [CommRing R] [HopfAlgebra B R]
    [Module.Finite B R] (e : R) (he : IsIdempotentElem e)
    (hε : traceClosedMap B B (Bialgebra.counitAlgHom B R e) = 1)
    (hS : traceClosedMap B R (HopfAlgebra.antipodeAlgHom B R e) = traceClosedMap B R e)
    (hΔ : traceClosedMap B (R ⊗[B] R) (Bialgebra.comulAlgHom B R e * (e ⊗ₜ[B] e)) =
      traceClosedMap B (R ⊗[B] R) (e ⊗ₜ[B] e)) :
    Bialgebra.counitAlgHom B R e = 1 ∧ HopfAlgebra.antipodeAlgHom B R e = e ∧
      Bialgebra.comulAlgHom B R e * (e ⊗ₜ[B] e) = e ⊗ₜ[B] e :=
  trace_idempotent_group B e he (Bialgebra.counitAlgHom B R)
    (HopfAlgebra.antipodeAlgHom B R) (Bialgebra.comulAlgHom B R) hε hS hΔ

end Q484.Crystal

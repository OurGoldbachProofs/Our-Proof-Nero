import Q484.Crystal.TraceIdempotentGroup

namespace Q484.Crystal
open IsLocalRing
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 1200000
variable (B : Type*) [CommRing B] [IsLocalRing B]
    {R A : Type*} [CommRing R] [CommRing A] [Algebra B R] [Algebra B A]

def traceClosedInduced (f : R →ₐ[B] A) :
    R ⧸ (maximalIdeal B).map (algebraMap B R) →+*
      A ⧸ (maximalIdeal B).map (algebraMap B A) :=
  Ideal.Quotient.lift _ ((traceClosedMap B A).comp f.toRingHom) (by
    have h : (maximalIdeal B).map (algebraMap B R) ≤
        Ideal.comap f.toRingHom ((maximalIdeal B).map (algebraMap B A)) := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro b hb
      change f (algebraMap B R b) ∈ (maximalIdeal B).map (algebraMap B A)
      rw [f.commutes]
      exact Ideal.mem_map_of_mem _ hb
    intro r hr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h hr))

theorem traceClosedInduced_mk (f : R →ₐ[B] A) (r : R) :
    traceClosedInduced B f (traceClosedMap B R r) = traceClosedMap B A (f r) := rfl

variable {k H : Type*} [Field k] [CommRing H] [Algebra k H]
    (q : H ≃+* R ⧸ (maximalIdeal B).map (algebraMap B R))
    (sc : ∀ a : k, ∃ b : B, q (algebraMap k H a) = traceClosedMap B R (algebraMap B R b))

theorem traceClosedTensor_scalar
    (c : k →+* B ⧸ (maximalIdeal B).map (algebraMap B B))
    (hc : ∀ a, q (algebraMap k H a) = traceClosedInduced B (Algebra.ofId B R) (c a)) :
    ∀ a : k, ∃ b : B, q (algebraMap k H a) = traceClosedMap B R (algebraMap B R b) := by
  intro a
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (c a)
  refine ⟨b,?_⟩
  rw [hc,← hb]
  exact traceClosedInduced_mk B (Algebra.ofId B R) b

def traceClosedTensor :
    H ⊗[k] H →+* (R ⊗[B] R) ⧸ (maximalIdeal B).map (algebraMap B (R ⊗[B] R)) := by
  let C := (R ⊗[B] R) ⧸ (maximalIdeal B).map (algebraMap B (R ⊗[B] R))
  let l : R →ₐ[B] R ⊗[B] R := Algebra.TensorProduct.includeLeft
  let r : R →ₐ[B] R ⊗[B] R := Algebra.TensorProduct.includeRight
  let u : H →+* C := (traceClosedInduced B l).comp q.toRingHom
  let v : H →+* C := (traceClosedInduced B r).comp q.toRingHom
  letI : Algebra k C := (u.comp (algebraMap k H)).toAlgebra
  let L : H →ₐ[k] C := { u with commutes' := fun _ => rfl }
  let D : H →ₐ[k] C := { v with
    commutes' := by
      intro a
      obtain ⟨b,hb⟩ := sc a
      change traceClosedInduced B r (q (algebraMap k H a)) =
        traceClosedInduced B l (q (algebraMap k H a))
      rw [hb,traceClosedInduced_mk,traceClosedInduced_mk,r.commutes,l.commutes] }
  exact (Algebra.TensorProduct.lift L D (fun _ _ => mul_comm _ _)).toRingHom

theorem traceClosedTensor_tmul (x z : R) (y w : H)
    (hx : traceClosedMap B R x = q y) (hz : traceClosedMap B R z = q w) :
    traceClosedMap B (R ⊗[B] R) (x ⊗ₜ[B] z) = traceClosedTensor B q sc (y ⊗ₜ[k] w) := by
  let l : R →ₐ[B] R ⊗[B] R := Algebra.TensorProduct.includeLeft
  let r : R →ₐ[B] R ⊗[B] R := Algebra.TensorProduct.includeRight
  change _ = traceClosedInduced B l (q y) * traceClosedInduced B r (q w)
  rw [← hx,← hz,traceClosedInduced_mk,traceClosedInduced_mk,← map_mul]
  change _ = traceClosedMap B (R ⊗[B] R) ((x ⊗ₜ[B] (1:R)) * ((1:R) ⊗ₜ[B] z))
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem traceClosedTensor_red (x : R) (y : H) (hx : traceClosedMap B R x = q y) :
    traceClosedMap B (R ⊗[B] R) (x ⊗ₜ[B] x) = traceClosedTensor B q sc (y ⊗ₜ[k] y) :=
  traceClosedTensor_tmul B q sc x x y y hx hx

end
end Q484.Crystal

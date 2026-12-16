import Mathlib

namespace Q484.Crystal
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R]

theorem trace_transport_bivar_root (P : R[X][X]) :
    P.eval₂ (aeval (AdjoinRoot.of P X) : R[X] →ₐ[R] AdjoinRoot P).toRingHom
      (AdjoinRoot.root P) = 0 := by
  have he : (aeval (AdjoinRoot.of P X) : R[X] →ₐ[R] AdjoinRoot P) =
      AdjoinRoot.ofAlgHom R P := Polynomial.algHom_ext (aeval_X _)
  rw [he]
  exact AdjoinRoot.eval₂_root P

theorem trace_transport_basis_cubic (P : R[X][X]) (hm : P.Monic) (hd : P.natDegree = 3) :
    ∃ e : AdjoinRoot P ≃ₗ[R] (Fin 3 → R[X]), ∀ f, e.symm f =
      ∑ i : Fin 3, (AdjoinRoot.root P)^(i:ℕ) * AdjoinRoot.of P (f i) := by
  let b : Module.Basis (Fin 3) R[X] (AdjoinRoot P) :=
    (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hd)
  refine ⟨b.equivFun.restrictScalars R, fun f => ?_⟩
  change b.equivFun.symm f = _
  rw [Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold b
  rw [Module.Basis.reindex_apply, (AdjoinRoot.powerBasis' hm).basis_eq_pow,
    Algebra.smul_def]
  exact mul_comm _ _

set_option maxHeartbeats 1200000 in
theorem trace_transport_basis_swap (P Q : R[X][X]) (hm : Q.Monic) (hd : Q.natDegree = 3)
    (hp : P.eval₂ (aeval (AdjoinRoot.root Q) : R[X] →ₐ[R] AdjoinRoot Q).toRingHom
      (AdjoinRoot.of Q X) = 0)
    (hq : Q.eval₂ (aeval (AdjoinRoot.root P) : R[X] →ₐ[R] AdjoinRoot P).toRingHom
      (AdjoinRoot.of P X) = 0) :
    ∃ e : AdjoinRoot P ≃ₗ[R] (Fin 3 → R[X]), ∀ v, e.symm v =
      ∑ i : Fin 3, (AdjoinRoot.of P X)^(i:ℕ) * aeval (AdjoinRoot.root P) (v i) := by
  let f := AdjoinRoot.liftAlgHom P (aeval (AdjoinRoot.root Q)) (AdjoinRoot.of Q X) hp
  let g := AdjoinRoot.liftAlgHom Q (aeval (AdjoinRoot.root P)) (AdjoinRoot.of P X) hq
  have fx (p : R[X]) : f (AdjoinRoot.of P p) = aeval (AdjoinRoot.root Q) p :=
    AdjoinRoot.liftAlgHom_of P (aeval (AdjoinRoot.root Q)) (AdjoinRoot.of Q X) hp p
  have fy : f (AdjoinRoot.root P) = AdjoinRoot.of Q X :=
    AdjoinRoot.liftAlgHom_root P (aeval (AdjoinRoot.root Q)) (AdjoinRoot.of Q X) hp
  have gx (p : R[X]) : g (AdjoinRoot.of Q p) = aeval (AdjoinRoot.root P) p :=
    AdjoinRoot.liftAlgHom_of Q (aeval (AdjoinRoot.root P)) (AdjoinRoot.of P X) hq p
  have gy : g (AdjoinRoot.root Q) = AdjoinRoot.of P X :=
    AdjoinRoot.liftAlgHom_root Q (aeval (AdjoinRoot.root P)) (AdjoinRoot.of P X) hq
  have fg : f.comp g = AlgHom.id R (AdjoinRoot Q) := by
    apply AdjoinRoot.algHom_ext'
    · apply Polynomial.algHom_ext
      change f (g (AdjoinRoot.of Q X)) = AdjoinRoot.of Q X
      rw [gx, aeval_X, fy]
    · change f (g (AdjoinRoot.root Q)) = AdjoinRoot.root Q
      rw [gy, fx, aeval_X]
  have gf : g.comp f = AlgHom.id R (AdjoinRoot P) := by
    apply AdjoinRoot.algHom_ext'
    · apply Polynomial.algHom_ext
      change g (f (AdjoinRoot.of P X)) = AdjoinRoot.of P X
      rw [fx, aeval_X, gy]
    · change g (f (AdjoinRoot.root P)) = AdjoinRoot.root P
      rw [fy, gx, aeval_X]
  let E := AlgEquiv.ofAlgHom f g fg gf
  obtain ⟨e, he⟩ := trace_transport_basis_cubic Q hm hd
  refine ⟨E.toLinearEquiv.trans e, fun v => ?_⟩
  change g (e.symm v) = _
  rw [he, map_sum]
  simp only [map_mul, map_pow, gy, gx]

end
end Q484.Crystal


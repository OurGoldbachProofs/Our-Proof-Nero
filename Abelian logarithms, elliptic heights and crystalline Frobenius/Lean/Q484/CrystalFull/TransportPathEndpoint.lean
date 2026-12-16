import Q484.CrystalFull.TransportPathClosed
import Q484.CrystalFull.TransportEvalDeriv

namespace Q484.Crystal
open Polynomial KaehlerDifferential
universe u
variable {R S B : Type u} [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra R B]
  (δ : Derivation R S S) {N : ℕ}
local notation "A" => AdjoinRoot (X^N : S[X])
local notation "π" => AdjoinRoot.mk (X^N : S[X])
local notation "t" => AdjoinRoot.root (X^N : S[X])
set_option maxHeartbeats 3000000

theorem transport_path_endpoint (hN : (N:S) = 0) (d : Derivation R A A)
    (hd : ∀ P : S[X], d (π P) = π (transportCoeffDeriv δ P))
    (f : B →ₐ[R] A) (G : Ω[B⁄R] →ₗ[R] A)
    (hG : ∀ x y, G (x • D R B y) = f x * d (f y))
    (e : A →ₐ[S] S) (P : Ω[B⁄R] →ₗ[R] Ω[S⁄R])
    (hp : ∀ x y, P (x • D R B y) = e (f x) • D R S (e (f y)))
    (w : Ω[B⁄R]) :
    δ.liftKaehlerDifferential (P w) =
      e (G w) + e (traceTruncForm hN f w) * δ (e t) := by
  let l := (e.restrictScalars R).toLinearMap
  refine (kahler_add_ext ((δ.liftKaehlerDifferential.restrictScalars R).comp P)
    ((l.comp G) + δ (e t) • (l.comp (traceTruncForm hN f))) (fun x y => ?_) w).trans ?_
  · change δ.liftKaehlerDifferential (P (x • D R B y)) =
      e (G (x • D R B y)) + δ (e t) * e (traceTruncForm hN f (x • D R B y))
    simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,hG,
      trace_trunc_form_pair,hp,map_smul,δ.liftKaehlerDifferential_comp_D,smul_eq_mul]
    simp only [map_mul]
    rw [transport_trunc_eval_deriv δ hN d hd e (f y)]
    ring
  · change e (G w) + δ (e t) * e (traceTruncForm hN f w) = _
    rw [mul_comm]

end Q484.Crystal



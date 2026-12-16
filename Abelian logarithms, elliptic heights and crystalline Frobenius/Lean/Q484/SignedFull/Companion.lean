import Mathlib

namespace Q484.Signed
open scoped Matrix
variable {L V : Type*} [Field L] [AddCommGroup V] [Module L V]

theorem companionExpansion (φ : Module.End L V) (ω : V) (e : V ≃ₗ[L] (Fin 2 → L))
    (hω : e ω = ![1, 0]) (hφ : e (φ ω) = ![0, 1]) (v : V) :
    v = e v 0 • ω + e v 1 • φ ω := by
  apply e.injective
  rw [map_add, map_smul, map_smul, hω, hφ]
  funext i
  fin_cases i <;> simp

theorem companionAction (p a : L) (φ : Module.End L V) (ω : V)
    (e : V ≃ₗ[L] (Fin 2 → L)) (hω : e ω = ![1, 0]) (hφ : e (φ ω) = ![0, 1])
    (hrel : φ (φ ω) = (a / p) • φ ω - (1 / p) • ω) (v : V) :
    e (φ v) = !![0, -(1 / p); 1, a / p] *ᵥ e v := by
  calc
    e (φ v) = e (φ (e v 0 • ω + e v 1 • φ ω)) :=
      congrArg (fun w => e (φ w)) (companionExpansion φ ω e hω hφ v)
    _ = _ := by
      rw [map_add, map_smul, map_smul, hrel]
      funext i
      fin_cases i <;> simp [hω, hφ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem companionSquare (p a : L) (φ : Module.End L V) (ω : V)
    (e : V ≃ₗ[L] (Fin 2 → L)) (hω : e ω = ![1, 0]) (hφ : e (φ ω) = ![0, 1])
    (hrel : φ (φ ω) = (a / p) • φ ω - (1 / p) • ω) (v : V) :
    e (((1 - φ)^2 : Module.End L V) v) = (1 - !![0, -(1 / p); 1, a / p])^2 *ᵥ e v := by
  have step (w : V) : e ((1 - φ : Module.End L V) w) = (1 - !![0, -(1 / p); 1, a / p]) *ᵥ e w := by
    change e (w - φ w) = _
    rw [map_sub, companionAction p a φ ω e hω hφ hrel, Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [pow_two, mul_apply_eq_comp, step, step, Matrix.mulVec_mulVec, pow_two]

theorem companionTransverse (A B : L) (φ : Module.End L V) (ω η : V)
    (e : V ≃ₗ[L] (Fin 2 → L)) (hω : e ω = ![1, 0]) (hφ : e (φ ω) = ![0, 1])
    (hchange : φ ω = A • ω + B • η) : B ≠ 0 := by
  intro h
  have he := congrFun (congrArg e hchange) 1
  simp [hφ, hω, h] at he

theorem companionMarked (A B : L) (φ : Module.End L V) (ω η : V)
    (e d : V ≃ₗ[L] (Fin 2 → L)) (hω : e ω = ![1, 0]) (hφ : e (φ ω) = ![0, 1])
    (hdω : d ω = ![1, 0]) (hdη : d η = ![0, 1]) (hchange : φ ω = A • ω + B • η)
    (v : V) (u : Bool) :
    (if u then -(d v 1) else d v 0) = (if u then -B * e v 1 else e v 0 + A * e v 1) := by
  have h := congrArg d (companionExpansion φ ω e hω hφ v)
  rw [h, hchange]
  cases u <;> simp [hdω, hdη] <;> ring

end Q484.Signed

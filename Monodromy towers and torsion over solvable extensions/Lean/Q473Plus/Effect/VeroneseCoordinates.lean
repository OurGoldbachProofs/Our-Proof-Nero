import Q473Plus.Effect.VeroneseInverse
namespace Q473Plus.Effect
open Matrix
variable {K : Type} [Field K] [DecidableEq K] [Encodable K] {m n a : ℕ}

def veroneseRight (A : Matrix (Fin m) (Fin a → Fin n) K)
    (sur : Function.Surjective A.mulVec) :
    {B : Matrix (Fin a → Fin n) (Fin m) K // A * B = 1} :=
  let check := fun c : Fin m → (Fin a → Fin n) → K => decide (∀ j, A.mulVec (c j) = Pi.single j 1)
  have witness : ∃ c, check c = true := by
    choose c hc using fun j => sur (Pi.single j 1)
    exact ⟨c,decide_eq_true hc⟩
  let decode := fun k : ℕ => (Encodable.decode (α := Fin m → (Fin a → Fin n) → K) k).getD 0
  have onto : Function.Surjective decode := by
    intro c
    exact ⟨Encodable.encode c,by simp [decode]⟩
  let hit := certificate decode onto check witness
  ⟨Matrix.of (fun i j => hit.val j i), by
    have eq : ∀ j, A.mulVec (hit.val j) = Pi.single j 1 := of_decide_eq_true hit.property
    apply Matrix.ext
    intro i j
    change (A.mulVec (hit.val j)) i = _
    rw [eq,Pi.single_apply,Matrix.one_apply]⟩

theorem coordinate_eval (A : Matrix (Fin m) (Fin a → Fin n) K)
    (sur : Function.Surjective A.mulVec) (b : Fin m → K)
    (E : (Fin m → K) →ₗ[K] K) (P : Fin n → K)
    (ev : ∀ w, E (fun d => A d w) = ∏ i, P (w i)) :
    (wordForm ((veroneseRight A sur).val.mulVec b)).eval P = E b := by
  rw [evaluated_products A E P ev,mulVec_mulVec,(veroneseRight A sur).property,one_mulVec]
end Q473Plus.Effect

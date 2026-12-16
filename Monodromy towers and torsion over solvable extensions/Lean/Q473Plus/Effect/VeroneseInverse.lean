import Q473Plus.Effect.VeroneseSearch
namespace Q473Plus.Effect
open Matrix
variable {K : Type} [Field K] [DecidableEq K] [Encodable K] {m n : ℕ}

def decodeColumns (k : ℕ) : Fin m → Fin n → K :=
  (Encodable.decode k).getD 0

theorem columns_onto : Function.Surjective (decodeColumns (K := K) (m := m) (n := n)) := by
  intro c
  exact ⟨Encodable.encode c,by simp [decodeColumns]⟩

def productInverse (A : Matrix (Fin m) (Fin n) K)
    (sur : Function.Surjective A.mulVec) : {B : Matrix (Fin n) (Fin m) K // A * B = 1} :=
  let check := fun c : Fin m → Fin n → K => decide (∀ j, A.mulVec (c j) = Pi.single j 1)
  have witness : ∃ c, check c = true := by
    choose c hc using fun j => sur (Pi.single j 1)
    exact ⟨c,decide_eq_true hc⟩
  let hit := certificate decodeColumns columns_onto check witness
  ⟨Matrix.of (fun i j => hit.val j i), by
    have eq : ∀ j, A.mulVec (hit.val j) = Pi.single j 1 := of_decide_eq_true hit.property
    apply Matrix.ext
    intro i j
    change (A.mulVec (hit.val j)) i = _
    rw [eq,Pi.single_apply,Matrix.one_apply]⟩

theorem productInverse_solve (A : Matrix (Fin m) (Fin n) K)
    (sur : Function.Surjective A.mulVec) (b : Fin m → K) :
    A.mulVec ((productInverse A sur).val.mulVec b) = b := by
  rw [mulVec_mulVec,(productInverse A sur).property,one_mulVec]
end Q473Plus.Effect

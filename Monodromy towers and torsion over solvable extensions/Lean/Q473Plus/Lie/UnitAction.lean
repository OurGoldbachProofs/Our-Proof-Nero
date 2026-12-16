import Q473Plus.Lie.BlockAction
namespace Q473Plus.Lie.Nearby
open Matrix
variable {F I J T : Type} [Field F] [Fintype I] [DecidableEq I]
    {d m : J → ℕ}

theorem unit_action
    (E : ∀ i, Fin (d i) → Fin (d i) → Module.End F (I → F))
    (z : ∀ i, Fin (d i)) (B : ∀ i, Fin (m i) → I → F)
    (e : (Σ i, Fin (m i) × Fin (d i)) ≃ I) (P Q : Matrix I I F)
    (inv : P * Q = 1) (cols : ∀ j k a i, Q i (e ⟨j,k,a⟩) = E j a (z j) (B j k) i)
    (X : T → Matrix I I F) (C : ∀ i, T → Matrix (Fin (d i)) (Fin (d i)) F)
    (act : ∀ i b t v, X t *ᵥ (E i b (z i) v) =
      ∑ a, C i t a b • E i a (z i) v)
    (hm : ∀ i, 2 ≤ m i) : CommonRepeated (fun t => P * X t * Q) := by
  apply block_action e P Q inv X C _ hm
  intro i k b t r
  simp only [Matrix.mul_apply,cols]
  simpa only [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    using congrFun (act i b t (B i k)) r
end Q473Plus.Lie.Nearby

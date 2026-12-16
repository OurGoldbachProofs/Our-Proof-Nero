import Q473Plus.Lie.Multiplicity
namespace Q473Plus.Lie.Nearby
open Matrix
variable {I J B F : Type} [Field F] [Fintype I] [DecidableEq I]
    {m d : B → ℕ} (e : (Σ i, Fin (m i) × Fin (d i)) ≃ I)
    (P Q : Matrix I I F) (inv : P * Q = 1)
    (X : J → Matrix I I F) (C : ∀ i, J → Matrix (Fin (d i)) (Fin (d i)) F)
    (act : ∀ i k b t r, (X t * Q) r (e ⟨i,k,b⟩) =
      ∑ a, C i t a b * Q r (e ⟨i,k,a⟩))

include inv act in
theorem block_entry (i : B) (k : Fin (m i)) (b : Fin (d i)) (t : J) (r : I) :
    (P * X t * Q) r (e ⟨i,k,b⟩) =
      ∑ a, C i t a b * (1 : Matrix I I F) r (e ⟨i,k,a⟩) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [act,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← inv, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

include inv act in
theorem block_action (hm : ∀ i, 2 ≤ m i) :
    CommonRepeated (fun t => P * X t * Q) := by
  have entry := block_entry e P Q inv X C act
  apply commonRepeated_of_multiplicity e hm
  · intro i j hij k l a b t
    rw [entry]
    apply Finset.sum_eq_zero
    intro c _
    have h : e ⟨i,k,a⟩ ≠ e ⟨j,l,c⟩ := fun eq =>
      hij (congrArg Sigma.fst (e.injective eq))
    simp [Matrix.one_apply,h]
  · intro i k l hkl a b t
    rw [entry]
    apply Finset.sum_eq_zero
    intro c _
    have h : e ⟨i,k,a⟩ ≠ e ⟨i,l,c⟩ := by
      intro eq
      have he := e.injective eq
      simp [hkl] at he
    simp [Matrix.one_apply,h]
  · intro i k l a b t
    rw [entry,entry]
    apply Finset.sum_congr rfl
    intro c _
    simp [Matrix.one_apply,e.injective.eq_iff]
end Q473Plus.Lie.Nearby

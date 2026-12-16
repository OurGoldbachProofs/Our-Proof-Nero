import Q484.Stopping.TargetFrequency
import Q484.Stopping.TargetReindex

namespace Q484.Stopping
open Q484.Upper Q484.Criterion

theorem target_lattice {κ κ' : Type} [Fintype κ] [Fintype κ']
    {N n m b : ℕ} [NeZero N] (e : κ' ≃ κ) (S : AddSubgroup (κ → ZMod N))
    (A : Matrix κ (Fin n) ℤ) (B : Matrix (Fin n) κ ℤ) (h : B*A=1)
    (hm : S.index=m) (hf : FrequencyBudget S (ColumnMap N A).range b) :
    let S' := S.map (targetEquiv N e).toAddMonoidHom
    let A' := A.submatrix e id
    let B' := B.submatrix id e
    Function.LeftInverse (ColumnMap N B') (ColumnMap N A') ∧
    S'.index = m ∧ FrequencyBudget S' (ColumnMap N A').range b ∧
    (S' ⊔ (ColumnMap N A').range).index = (S ⊔ (ColumnMap N A).range).index ∧
    Nat.card (S' ⧸ ((S' ⊓ (ColumnMap N A').range).comap S'.subtype)) =
      Nat.card (S ⧸ ((S ⊓ (ColumnMap N A).range).comap S.subtype)) := by
  intro S' A' B'
  refine ⟨columnMap_target_split N e A B h, (target_index (targetEquiv N e) S).trans hm, ?_⟩
  have hr : (ColumnMap N A').range =
      (ColumnMap N A).range.map (targetEquiv N e).toAddMonoidHom := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨ColumnMap N A v,⟨v,rfl⟩,rfl⟩
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨v,rfl⟩
  rw [hr]
  exact ⟨target_frequency_budget (targetEquiv N e) S _ hf,
    target_sup_index (targetEquiv N e) S _,target_quotient_card (targetEquiv N e) S _⟩

end Q484.Stopping

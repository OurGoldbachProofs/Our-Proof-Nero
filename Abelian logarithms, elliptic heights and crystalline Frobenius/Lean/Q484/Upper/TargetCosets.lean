import Q484.Stopping.TargetLattice

namespace Q484.Upper
open Q484.Stopping Q484.Criterion
open scoped Classical

variable {κ κ' : Type} [Fintype κ] [Fintype κ']
    {N n m b : ℕ} [NeZero N] (e : κ' ≃ κ) (S : AddSubgroup (κ → ZMod N))
    (A : Matrix κ (Fin n) ℤ) (B : Matrix (Fin n) κ ℤ) (h : B*A=1)
    (hm : S.index=m) (hf : FrequencyBudget S (ColumnMap N A).range b)

noncomputable def targetCosets (B₀ : Matrix (Fin n) κ ℤ) (h₀ : B₀*A=1)
    (hm₀ : S.index=m) (hf₀ : FrequencyBudget S (ColumnMap N A).range b) :
    let S' := S.map (targetEquiv N e).toAddMonoidHom
    let A' := A.submatrix e id
    (S' ⧸ ((S' ⊓ (ColumnMap N A').range).comap S'.subtype)) ≃
      Fin (Nat.card (S ⧸ ((S ⊓ (ColumnMap N A).range).comap S.subtype))) := by
  intro S' A'
  letI := Fintype.ofFinite (S' ⧸ ((S' ⊓ (ColumnMap N A').range).comap S'.subtype))
  apply Fintype.equivFinOfCardEq
  rw [← Nat.card_eq_fintype_card]
  exact (target_lattice e S A B₀ h₀ hm₀ hf₀).2.2.2.2

include B h hm hf in
theorem targetCosetsTransfer (P : ℕ → ℕ → Prop) :
    let S' := S.map (targetEquiv N e).toAddMonoidHom
    let A' := A.submatrix e id
    let B' := B.submatrix id e
    let c₀ := Nat.card (S ⧸ ((S ⊓ (ColumnMap N A).range).comap S.subtype))
    let d₀ := (S ⊔ (ColumnMap N A).range).index
    (Function.LeftInverse (ColumnMap N B') (ColumnMap N A') →
      S'.index = m → FrequencyBudget S' (ColumnMap N A').range b →
      ∀ c d : ℕ, ((S' ⧸ ((S' ⊓ (ColumnMap N A').range).comap S'.subtype)) ≃ Fin c) →
      (S' ⊔ (ColumnMap N A').range).index = d → P c d) →
    P c₀ d₀ := by
  intro S' A' B' c₀ d₀ build
  obtain ⟨hs,hi,hf',hd,_⟩ := target_lattice e S A B h hm hf
  exact build hs hi hf' c₀ d₀ (targetCosets e S A B h hm hf) hd

include B h hm hf in
theorem targetCosetsReturn (P : ℕ → ℕ → Prop) :
    let S' := S.map (targetEquiv N e).toAddMonoidHom
    let A' := A.submatrix e id
    let B' := B.submatrix id e
    let c₀ := Nat.card (S ⧸ ((S ⊓ (ColumnMap N A).range).comap S.subtype))
    (Function.LeftInverse (ColumnMap N B') (ColumnMap N A') →
      S'.index = m → FrequencyBudget S' (ColumnMap N A').range b →
      ((S' ⧸ ((S' ⊓ (ColumnMap N A').range).comap S'.subtype)) ≃ Fin c₀) →
      P c₀ (S' ⊔ (ColumnMap N A').range).index) →
    P c₀ (S ⊔ (ColumnMap N A).range).index := by
  intro S' A' B' c₀ build
  obtain ⟨hs,hi,hf',hd,_⟩ := target_lattice e S A B h hm hf
  exact (congrArg (P c₀) hd).mp (build hs hi hf' (targetCosets e S A B h hm hf))

end Q484.Upper


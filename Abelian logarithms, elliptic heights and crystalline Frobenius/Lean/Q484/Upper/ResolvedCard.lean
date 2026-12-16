import Q484.Criterion.ColumnRange

namespace Q484.Upper
open Q484.Criterion Q484.Tensor
open scoped Classical

theorem resolvedCard {ι : Type} [Fintype ι] {N n₀ b : ℕ} [NeZero N]
    (Sg : AddSubgroup (ι → ZMod N)) (A' : Matrix ι (Fin n₀) ℤ) (enum : Fin b ≃ ι)
    (B : Matrix (Fin n₀) ι ℤ) (hBA : B * A' = 1) :
    let d₀ := (Sg ⊔ (ColumnMap N A').range).index
    let D := Fin (Nat.card (Sg ⧸ ((Sg ⊓ (ColumnMap N A').range).comap Sg.subtype)))
    let v := fun t y => A' (enum y) t
    Nat.card D * (d₀*N^n₀) = N^b ∧ Fintype.card D ≤ N^b ∧ ∀ t, v t ≠ 0 := by
  intro d₀ D v
  have hr : Nat.card (ColumnMap N A').range = N ^ n₀ :=
    (Nat.card_congr (Equiv.ofInjective (ColumnMap N A')
      (columnMap_split N A' B hBA).injective).symm).trans (grid_card N n₀)
  have hg : Nat.card (ι → ZMod N) = N ^ b := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card,
      ← Fintype.card_congr enum, Fintype.card_fin]
  have hc : Nat.card D * (d₀*N^n₀) = N^b := by
    unfold D
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← hr, ← hg]
    exact coset_frequency_count Sg (ColumnMap N A').range
  refine ⟨hc, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card]
    exact Nat.le_of_dvd (pow_pos (NeZero.pos N) b) ⟨_, hc.symm⟩
  · intro t ht
    have hzero (y : ι) : A' y t = 0 := by
      obtain ⟨z,rfl⟩ := enum.surjective y
      exact congrFun ht z
    have hdiag := congrArg (fun M : Matrix (Fin n₀) (Fin n₀) ℤ => M t t) hBA
    simp [Matrix.mul_apply, hzero] at hdiag

end Q484.Upper


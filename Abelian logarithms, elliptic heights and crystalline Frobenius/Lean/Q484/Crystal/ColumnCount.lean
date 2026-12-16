import Q484.Crystal.Columns

namespace Q484.Crystal

variable {ι κ : Type*}

def colEquiv : Col ι κ ≃ (Unit ⊕ (ι × Fin 2) ⊕ κ ⊕ (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) where
  toFun
    | .scalar => .inl ()
    | .log i a => .inr (.inl (i, a))
    | .center j => .inr (.inr (.inl j))
    | .moving a b => .inr (.inr (.inr (.inl (a, b))))
    | .fixed a b => .inr (.inr (.inr (.inr (a, b))))
  invFun
    | .inl _ => .scalar
    | .inr (.inl (i, a)) => .log i a
    | .inr (.inr (.inl j)) => .center j
    | .inr (.inr (.inr (.inl (a, b)))) => .moving a b
    | .inr (.inr (.inr (.inr (a, b)))) => .fixed a b
  left_inv := by intro c; cases c <;> rfl
  right_inv := by
    rintro (⟨⟩ | ⟨i, a⟩ | j | ⟨a, b⟩ | ⟨a, b⟩) <;> rfl

@[instance_reducible] def colFintype (ι κ : Type*) [Fintype ι] [Fintype κ] : Fintype (Col ι κ) :=
  Fintype.ofEquiv _ colEquiv.symm

theorem col_card [Fintype ι] [Fintype κ] [Fintype (Col ι κ)] :
    Fintype.card (Col ι κ) = 9 + 2 * Fintype.card ι + Fintype.card κ := by
  rw [Fintype.card_congr colEquiv]
  simp [Fintype.card_sum, Fintype.card_prod]
  omega

theorem col_dimension (K : Type*) [Field K] [Fintype ι] [Fintype κ] :
    Module.finrank K (Col ι κ → K) = 9 + 2 * Fintype.card ι + Fintype.card κ := by
  let _ := colFintype ι κ
  rw [Module.finrank_pi, col_card]

theorem col_functional {K : Type*} [Field K] [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
    (f : (Col ι κ → K) →ₗ[K] K) (v : Col ι κ → K) :
    f v = ∑ i, v i * f (Pi.single i 1) := by
  have e : (∑ i, v i • (Pi.single i 1 : Col ι κ → K)) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg f e.symm

end Q484.Crystal

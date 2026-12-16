import Q484.Compression.SelectedCoordinate

namespace Q484.Compression
variable {α β γ τ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem selection_frequency_bound (r : α × (β × γ) → ℤ) (f : α → β) (g : α → γ)
    (R : α → ℕ) (hr : ∀ a b c, (r (a,b,c)).natAbs ≤ R a) :
    (selectionFrequency r f g).natAbs ≤ ∏ a, R a := by
  classical
  unfold selectionFrequency
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul]
    exact Nat.mul_le_mul (hr _ _ _) ih

theorem selection_delta_bound [DecidableEq α] (r : α × (β × γ) → ℤ) (f : α → β)
    (v : (α → γ) → τ → ℤ) (R : α → ℕ) (V : τ → ℕ)
    (hr : ∀ a b c, (r (a,b,c)).natAbs ≤ R a)
    (hv : ∀ g t, (v g t).natAbs ≤ V t) (t : τ) :
    (directionDelta v (selectionFrequency r f) t).natAbs ≤
      Fintype.card (α → γ) * ((∏ a, R a) * V t) := by
  refine (directionDelta_natAbs_le _ _ _).trans ?_
  calc
    _ ≤ ∑ _g : α → γ, (∏ a, R a) * V t :=
      Finset.sum_le_sum fun g _ =>
        Nat.mul_le_mul (selection_frequency_bound r f g R hr) (hv g t)
    _ = _ := by simp

end Q484.Compression


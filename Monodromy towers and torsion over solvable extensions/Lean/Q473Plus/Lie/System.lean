import Q473Plus.Lie.SplitRow
namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas

abbrev Width (n r : ℕ) := n + (n*n + (n*r + 3))

def labels (n r : ℕ) :
    (Fin n ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin r) ⊕ Fin 3) ≃ Fin (Width n r) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv

def slots (n r : ℕ) : Slots n r (Width n r) where
  x i := labels n r (.inl i)
  P i j := labels n r (.inr (.inl (i,j)))
  Q i j := labels n r (.inr (.inr (.inl (i,j))))
  u i := labels n r (.inr (.inr (.inr i)))

variable {n r : ℕ} {R σ : Type}

theorem assign (x : Fin n → R) (P : Fin n → Fin n → R) (Q : Fin n → Fin r → R)
    (u : Fin 3 → R) :
    ∃ y : Fin (Width n r) → R, (∀ i, y ((slots n r).x i) = x i) ∧
      (∀ i j, y ((slots n r).P i j) = P i j) ∧
      (∀ i j, y ((slots n r).Q i j) = Q i j) ∧
      ∀ i, y ((slots n r).u i) = u i := by
  refine ⟨(Sum.elim x (Sum.elim (Function.uncurry P)
    (Sum.elim (Function.uncurry Q) u))) ∘ (labels n r).symm,?_⟩
  simp [slots,Function.uncurry]

def eqIndex (n : ℕ) : (Fin n ⊕ (Fin n × Fin n) ⊕ Fin 1) ≃ Fin (n+(n*n+1)) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
    finSumFinEquiv)).trans finSumFinEquiv

namespace Tensors
variable (a : Tensors (Formula ℤ σ) n r)

def system : Fin (n+(n*n+1)) → Row σ (Width n r) :=
  (Sum.elim (a.residualRow (slots n r))
    (Sum.elim (Function.uncurry (a.splitRow (slots n r)))
      (fun _ => a.detectRow (slots n r)))) ∘ (eqIndex n).symm

theorem system_iff (p : Row σ (Width n r) → Prop) :
    (∀ i, p (a.system i)) ↔ (∀ k, p (a.residualRow (slots n r) k)) ∧
      (∀ k j, p (a.splitRow (slots n r) k j)) ∧ p (a.detectRow (slots n r)) := by
  constructor
  · intro h
    refine ⟨fun k => ?_,fun k j => ?_,?_⟩
    · simpa [system] using h (eqIndex n (.inl k))
    · simpa [system,Function.uncurry] using h (eqIndex n (.inr (.inl (k,j))))
    · simpa [system] using h (eqIndex n (.inr (.inr 0)))
  · rintro ⟨h,g,f⟩ i
    obtain ⟨z,rfl⟩ := (eqIndex n).surjective i
    rcases z with k | ⟨k,j⟩ | t
    · simpa [system] using h k
    · simpa [system,Function.uncurry] using g k j
    · simpa [system] using f

end Tensors
end Q473Plus.Lie.Grid

import Q484.Smooth.JetLayers

namespace Q484.Local
noncomputable section

def discIndices (n A : ℕ) : Finset (Fin n → ℕ) :=
  Q484.Smooth.jetIndices n (A + 1)

theorem mem_discIndices (n A : ℕ) (k : Fin n → ℕ) :
    k ∈ discIndices n A ↔ (∑ i, k i) ≤ A := by
  rw [discIndices, Q484.Smooth.mem_jetIndices, Nat.lt_succ_iff]

variable {l n : ℕ}

def discIndex (j : Fin l → ℕ) (a : Fin n → ℕ) : (Fin l ⊕ Fin n) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim j a)

@[simp] theorem discIndex_apply (j : Fin l → ℕ) (a : Fin n → ℕ) (i : Fin l ⊕ Fin n) :
    discIndex j a i = Sum.elim j a i := by
  change Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm (Sum.elim j a)) i = _
  rw [Equiv.apply_symm_apply]

theorem discIndex_degree (j : Fin l → ℕ) (a : Fin n → ℕ) :
    (discIndex j a).degree = (∑ i, j i) + ∑ i, a i := by
  change (discIndex j a).sum (fun _ v => v) = _
  rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp

end
end Q484.Local

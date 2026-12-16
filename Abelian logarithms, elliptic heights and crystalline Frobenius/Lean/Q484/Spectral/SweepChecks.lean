import Q484.Spectral.Sweep

namespace Q484.Spectral

/-- Solve the distinguished port after the two independent endpoint
permutations. Signs attached to permutation entries leave support unchanged. -/
theorem modular_port_iff {m : ℕ} (a b : Equiv.Perm (ZMod m)) (x s : ZMod m) :
    b (a x) + s = 0 ↔ x = a.symm (b.symm (-s)) := by
  rw [← eq_neg_iff_add_eq_zero, ← b.eq_symm_apply, ← a.eq_symm_apply]

/-- Appendix B, lines 5148–5164, for one shared index. Each check has one
distinguished symbol. Other ports receive either fixed free inputs or copies
of symbols at higher cells. A distinguished free output may also be included
as a check with no outgoing copies. -/
theorem modular_sweep_unique {I P : Type*} [Finite I] [Fintype P]
    (m : ℕ) (score : I → ℝ)
    (source : (i : I) → P → ZMod m ⊕ {j : I // score i < score j})
    (outCell outCheck : I → Equiv.Perm (ZMod m))
    (inCell inCheck : I → P → Equiv.Perm (ZMod m)) :
    ∃! word : I → ZMod m, ∀ i,
      outCheck i (outCell i (word i)) +
        (∑ p : P, inCheck i p (inCell i p
          ((source i p).elim id (fun j => word j.val)))) = 0 := by
  let rule := fun (i : I) (higher : (j : I) → score i < score j → ZMod m) =>
    (outCell i).symm ((outCheck i).symm
      (-(∑ p : P, inCheck i p (inCell i p
        ((source i p).elim id (fun j => higher j.val j.property))))))
  obtain ⟨word, hw, hu⟩ := sweep_unique score (fun _ => ZMod m) rule
  refine ⟨word, fun i => (modular_port_iff _ _ _ _).mpr (hw i), ?_⟩
  intro other ho
  exact hu other (fun i => (modular_port_iff _ _ _ _).mp (ho i))

end Q484.Spectral

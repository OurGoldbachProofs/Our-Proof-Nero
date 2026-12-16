import Q484.Arch.ShiftedJet

namespace Q484.Smooth

theorem jetReindex {I T X : Type*} [Fintype I] [DecidableEq T] {d : ℕ}
    (S : Finset (Fin d → ℕ)) (hS : ∀ a ∈ S, ∀ b, b ≤ a → b ∈ S)
    (e : I ≃ T × ↥S) (p : Equiv.Perm T)
    (a : T → (Fin d → ℕ) → ℂ) (c : T → (Fin d → ℕ) → X → ℂ)
    (i : I) (x : X) :
    (Arch.shiftedJet S e p a * Matrix.of (fun j y => c (e j).1 (e j).2.val y)) i x =
      let t := p.symm (e i).1
      ∑ b ∈ Finset.Iic (e i).2.val, a t ((e i).2.val - b) * c t b x := by
  let t := p.symm (e i).1
  dsimp only
  rw [Matrix.mul_apply]
  simp only [Arch.shiftedJet, Matrix.of_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => (e j).2.val) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Iic.mpr (Finset.mem_filter.mp hj).2.2
  · intro j hj k hk he
    exact e.injective (Prod.ext (p.injective
      ((Finset.mem_filter.mp hj).2.1.symm.trans (Finset.mem_filter.mp hk).2.1))
      (Subtype.ext he))
  · intro b hb
    have hle := Finset.mem_Iic.mp hb
    refine ⟨e.symm (t, ⟨b, hS _ (e i).2.property b hle⟩), ?_, ?_⟩
    · rw [Finset.mem_filter, e.apply_symm_apply]
      exact ⟨Finset.mem_univ _, (p.apply_symm_apply _).symm, hle⟩
    · simp
  · intro j hj
    have he : (e j).1 = p.symm (e i).1 := by
      rw [(Finset.mem_filter.mp hj).2.1, p.symm_apply_apply]
    rw [he]

end Q484.Smooth

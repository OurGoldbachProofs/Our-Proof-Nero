import Q473Plus.Lie.MatrixUnits

namespace Q473Plus.Lie.Nearby
variable {F M I : Type} [Field F] [AddCommGroup M] [Module F M]
    [Fintype I] {m d : I → ℕ}

theorem matrix_units_independent
    (E : ∀ i, Fin (d i) → Fin (d i) → Module.End F M)
    (z : ∀ i, Fin (d i)) (B : ∀ i, Fin (m i) → M)
    (mul : ∀ i a b c, E i a b * E i b c = E i a c)
    (off : ∀ i j, i ≠ j → ∀ a b c e, E i a b * E j c e = 0)
    (cross : ∀ i a b c e, b ≠ c → E i a b * E i c e = 0)
    (fix : ∀ i k, E i (z i) (z i) (B i k) = B i k)
    (independent : ∀ i, LinearIndependent F (B i)) :
    LinearIndependent F (fun t : Σ i, Fin (m i) × Fin (d i) =>
      E t.1 t.2.2 (z t.1) (B t.1 t.2.1)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  rintro c hc ⟨i,k,a⟩
  apply Fintype.linearIndependent_iff.mp (independent i) (fun l => c ⟨i,l,a⟩) _ k
  have h := congrArg (E i (z i) a) hc
  simp only [map_sum,map_smul,map_zero,Fintype.sum_sigma,Fintype.sum_prod_type] at h
  rw [Finset.sum_eq_single i] at h
  · refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_eq_single a]
    · have eq : E i (z i) a (E i a (z i) (B i l)) = B i l :=
        (congrArg (fun f : Module.End F M => f (B i l)) (mul i (z i) a (z i))).trans (fix i l)
      rw [eq]
    · intro b _ hb
      have eq : E i (z i) a (E i b (z i) (B i l)) = 0 :=
        congrArg (fun f : Module.End F M => f (B i l)) (cross i (z i) a b (z i) hb.symm)
      rw [eq,smul_zero]
    · simp
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro l _
    apply Finset.sum_eq_zero
    intro b _
    have eq : E i (z i) a (E j b (z j) (B j l)) = 0 :=
      congrArg (fun f : Module.End F M => f (B j l)) (off i j hj.symm (z i) a b (z j))
    rw [eq,smul_zero]
  · simp

end Q473Plus.Lie.Nearby

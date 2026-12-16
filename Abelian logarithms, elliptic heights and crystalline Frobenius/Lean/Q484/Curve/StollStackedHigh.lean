import Q484.Curve.SigmaSimpleProjection

namespace Q484.Curve

variable {F I : Type*} [Field F] {g : ℕ}
    (m n d e : I → ℕ) (σ : I → Type*) (a : (Σ i, σ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (Jbase : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F))
    (l : I → ℕ) (ha : ∀ i s, a ⟨i,s⟩ = l i * n i)

theorem stollStackedEntry (v : Fin g → F) (j : Σ i, σ i)
    (b : Fin (e j.1) × Fin (n j.1)) (p : Fin (a j)) :
    stackedProjection n d e σ a T Jbase j b v p =
      T j.1 (Jbase v j.1 b.1) ⟨j.2,b.2,p⟩ := by
  have h := simpleProjectionL_algebraic F (fun s => a ⟨j.1,s⟩) (T j.1) j.2
    (Jbase v j.1 b.1) b.2 p
  simp only [Algebra.algebraMap_self_apply] at h
  exact h

include ha in
theorem stollStackedLow (hn : ∀ i, 0 < n i) (v : Fin g → F) :
    (∀ j : Σ i, σ i, m j.1*n j.1 < a j →
      ∀ b, stackedProjection n d e σ a T Jbase j b v = 0) ↔
    ∀ i, m i < l i → Jbase v i = 0 := by
  constructor
  · intro h i hi
    funext b
    apply (T i).injective
    change T i (Jbase v i b) = T i 0
    rw [map_zero]
    funext u
    obtain ⟨s,r,p⟩ := u
    have hj : m i*n i < a ⟨i,s⟩ := (ha i s).symm ▸ Nat.mul_lt_mul_of_pos_right hi (hn i)
    exact (stollStackedEntry n d e σ a T Jbase v ⟨i,s⟩ (b,r) p).symm.trans
      (congrFun (h ⟨i,s⟩ hj (b,r)) p)
  · intro h j hj b
    obtain ⟨i,s⟩ := j
    change m i*n i < a ⟨i,s⟩ at hj
    rw [ha] at hj
    have hi := Nat.lt_of_mul_lt_mul_right hj
    funext p
    rw [stollStackedEntry]
    change T i (Jbase v i b.1) ⟨s,b.2,p⟩ = 0
    rw [h i hi]
    exact congrFun (map_zero (T i)) _

include ha in
theorem stollStackedHigh [∀ i, Fintype (σ i)] (Ddim r : I → ℕ)
    (hd : ∀ i, d i = ∑ s, n i * a ⟨i,s⟩)
    (hdim : ∀ i, Ddim i = Fintype.card (σ i) * n i ^ 2)
    (pos : ∀ i, 0 < Ddim i) (rank : ∀ i, r i = m i * Ddim i) (v : Fin g → F) :
    (∀ j : Σ i, σ i, m j.1*n j.1 < a j →
      ∀ b, stackedProjection n d e σ a T Jbase j b v = 0) ↔
    ∀ i, r i < d i → Jbase v i = 0 := by
  have hn (i : I) : 0 < n i := by
    apply Nat.pos_of_ne_zero
    intro h
    have hi := pos i
    simp [hdim,h] at hi
  have he (i : I) : d i = l i * Ddim i := by
    rw [hd,hdim]
    simp only [ha,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    ring
  rw [stollStackedLow m n d e σ a T Jbase l ha hn v]
  have hi (i : I) : r i < d i ↔ m i < l i := by
    rw [rank,he]
    exact ⟨Nat.lt_of_mul_lt_mul_right,fun h => Nat.mul_lt_mul_of_pos_right h (pos i)⟩
  simp only [hi]

end Q484.Curve

import Q484.Compression.ColumnAction

noncomputable section
namespace Q484.Compression

variable {G : Type*} [AddCommGroup G] {m : ℕ}

/-- Each row samples the Taylor coefficients at the same group element,
weighted by the complementary coefficients of the multiplier. -/
def truncatedProductMatrix (y : G → Fin m → ℂ) :
    Matrix (G × Fin m) (G × Fin m) ℂ := by
  classical
  exact Matrix.of fun p q =>
    ∑ k ∈ Finset.range (p.2.val + 1),
      if h : k < m then
        if (p.1, (⟨k,h⟩ : Fin m)) = q then
          y p.1 ⟨p.2.val - k, lt_of_le_of_lt (Nat.sub_le _ _) p.2.isLt⟩
        else 0
      else 0

variable [Fintype G]

theorem truncatedProductMatrix_mul_apply {ι : Type*} (y : G → Fin m → ℂ)
    (A : Matrix (G × Fin m) ι ℂ) (p : G × Fin m) (j : ι) :
    (truncatedProductMatrix y * A) p j =
      truncatedProduct (fun i => A (p.1,i) j) (y p.1) p.2 := by
  classical
  simp only [Matrix.mul_apply, truncatedProductMatrix, Matrix.of_apply,
    Finset.sum_mul, truncatedProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkm : k < m := lt_of_le_of_lt
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) p.2.isLt
  simp [hkm, ite_mul, mul_comm]

/-- Lines 698–700, as a matrix identity on each retained column. -/
theorem truncatedProductMatrix_rectangleColumns (nodes : AddChar G ℂ → Fin m → ℂ)
    (j j' : AddChar G ℂ × Fin m) (χ : AddChar G ℂ) (c delta : ℂ)
    (hχ : ∀ x, j'.1 x = j.1 x * χ x)
    (hnode : nodes j'.1 j'.2 = nodes j.1 j.2 + delta) (p : G × Fin m) :
    (truncatedProductMatrix (m := m)
      (fun x i => c * χ x * delta ^ i.val / (i.val.factorial : ℂ)) *
        rectangleColumns nodes) p j = c * rectangleColumns nodes p j' := by
  rw [truncatedProductMatrix_mul_apply]
  exact congrFun (rectangleColumns_translate nodes j j' χ c delta hχ hnode p.1) p.2

end Q484.Compression

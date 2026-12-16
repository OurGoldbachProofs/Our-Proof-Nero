import Q484.Curve.StackedSpanRank

namespace Q484.Curve
variable {ι F L : Type*} [Finite ι] [Field F] [Field L] [Algebra F L]
  (m n a : ι → ℕ) (B : ι → Type*)
  (stack : ∀ j, Matrix (Fin (m j * n j)) (Fin (a j)) L)
  (generic : AlgebraicIndependent F (fun s : Σ j, Fin (m j * n j) × Fin (a j) =>
    stack s.1 s.2.1 s.2.2))

include generic in
theorem sigmaSaturated (j : ι) (hj : a j ≤ m j * n j) :
    Submodule.span L (Set.range fun k : Fin (min (m j*n j) (a j)) =>
      stack j (Fin.castLE (min_le_left _ _) k)) = ⊤ := by
  classical
  let M (i : ι) := (stack i).submatrix (Fin.castLE (min_le_left _ (a i))) id
  have rank := stackedRowDimension a (fun i => min (m i*n i) (a i))
    (fun i => splitThresholdReindex (m i*n i) (a i)) M
    (stackedGenericMin m n a stack generic) j
  apply Submodule.eq_of_le_of_finrank_eq le_top
  change Module.finrank L (Submodule.span L (Set.range fun k => M j k)) = _
  rw [rank]
  simp [min_eq_right hj]

include generic in
theorem sigmaAllRows (j : ι) :
    Submodule.span L (Set.range fun k : Fin (min (m j*n j) (a j)) =>
      stack j (Fin.castLE (min_le_left _ _) k)) =
      Submodule.span L (Set.range fun k => stack j k) := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    exact ⟨Fin.castLE (min_le_left _ _) k,rfl⟩
  · by_cases hj : a j ≤ m j * n j
    · rw [sigmaSaturated m n a stack generic j hj]
      exact le_top
    apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    exact ⟨⟨k.val,by rw [min_eq_left (lt_of_not_ge hj).le]; exact k.isLt⟩,rfl⟩

include generic in
theorem sigmaUnsaturated (w : ∀ j, B j → Fin (a j) → L) :
    (∀ j b, w j b ∈ Submodule.span L (Set.range fun k : Fin (min (m j*n j) (a j)) =>
      stack j (Fin.castLE (min_le_left _ _) k))) ↔
      ∀ j, m j * n j < a j → ∀ b, w j b ∈ Submodule.span L (Set.range fun k => stack j k) := by
  constructor
  · intro h j _ b
    rw [← sigmaAllRows m n a stack generic j]
    exact h j b
  · intro h j b
    by_cases hj : m j * n j < a j
    · rw [sigmaAllRows m n a stack generic j]
      exact h j hj b
    rw [sigmaSaturated m n a stack generic j (le_of_not_gt hj)]
    trivial

end Q484.Curve


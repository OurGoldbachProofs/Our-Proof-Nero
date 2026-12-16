import Q484.Corners.Fusion

namespace Q484.Corners

variable {X Λ I : Type*} [Fintype X] [DecidableEq X]
  [Fintype Λ] [DecidableEq Λ] [Fintype I] [DecidableEq I]

theorem fused_right_entry (A : Matrix X X ℂ) (e : Equiv.Perm X) (x y : X) :
    (A * finitePull e) x y = A x (e.symm y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (e.symm y) (Finset.mem_univ _)]
  · simp [finitePull]
  · intro z _ hz
    have hn : e z ≠ y := fun h => hz (e.injective (h.trans (e.apply_symm_apply y).symm))
    simp [finitePull, hn]

theorem fused_left_entry (A : Matrix X X ℂ) (e : Equiv.Perm X) (x y : X) :
    (finitePull e * A) x y = A (e x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (e x) (Finset.mem_univ _)]
  · simp [finitePull]
  · intro z _ hz
    simp [finitePull, Ne.symm hz]

/-- Each side of the fused inverse pair simply reindexes one matrix axis. -/
theorem fuse_bound (e : I → Equiv.Perm Λ)
    (C D : Matrix (X × (Λ × I)) (X × (Λ × I)) ℂ)
    (a b : ℝ) (hc : ∀ x y, ‖C x y‖ ≤ a) (hd : ∀ x y, ‖D x y‖ ≤ b) :
    let π := Equiv.prodCongr (Equiv.refl X) (labelPerm e)
    let L := C * finitePull π
    let R := finitePull π.symm * D
    (∀ x y, ‖L x y‖ ≤ a) ∧ (∀ x y, ‖R x y‖ ≤ b) := by
  intro π L R
  constructor
  · intro x y
    unfold L
    rw [fused_right_entry]
    exact hc _ _
  · intro x y
    unfold R
    rw [fused_left_entry]
    exact hd _ _

theorem fused_block_bound (A : I → Matrix X X ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hA : ∀ i x y, ‖A i x y‖ ≤ a) :
    ∀ x y, ‖Matrix.blockDiagonal A x y‖ ≤ a := by
  rintro ⟨x,i⟩ ⟨y,j⟩
  by_cases h : i = j
  · subst j
    simpa [Matrix.blockDiagonal] using hA i x y
  · simpa [Matrix.blockDiagonal, h] using ha

end Q484.Corners

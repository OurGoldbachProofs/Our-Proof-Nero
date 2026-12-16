import Q484.Smooth.GlobalShiftJointField

namespace Q484.Smooth

variable (Λ A : Type) [DecidableEq Λ] [DecidableEq A] {R G : Type} [Fintype R]
    {K : Type*} [Field K] {d J : ℕ}
    (U : R → Matrix (JetIndex d J × G) (JetIndex d J × G) K)

theorem globalShiftRowField_apply
    (i j : Λ × ((A × (R → G)) × (R → JetIndex d J))) :
    globalBlocks (fun _ : Λ => globalShiftJointField A U) i j =
      if i.1 = j.1 ∧ i.2.1.1 = j.2.1.1 then
        ∏ r, U r (i.2.2 r, i.2.1.2 r) (j.2.2 r, j.2.1.2 r) else 0 := by
  by_cases h : i.1 = j.1 <;>
    simp [globalBlocks, Matrix.blockDiagonal_apply, globalShiftJointField_apply, h]

theorem globalShiftRowField_clears {S : Type*} [CommRing S] [Algebra S K]
    (D : R → JetIndex d J × G → Ideal S)
    (h : ∀ r i j, IdealClears (D r i) (U r i j))
    (i j : Λ × ((A × (R → G)) × (R → JetIndex d J))) :
    IdealClears (∏ r, D r (i.2.2 r, i.2.1.2 r))
      (globalBlocks (fun _ : Λ => globalShiftJointField A U) i j) := by
  classical
  rw [globalShiftRowField_apply]
  split
  · suffices ∀ s : Finset R, IdealClears (∏ r ∈ s, D r (i.2.2 r, i.2.1.2 r))
        (∏ r ∈ s, U r (i.2.2 r, i.2.1.2 r) (j.2.2 r, j.2.1.2 r)) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.prod_empty]
      exact fun a _ => ⟨a, mul_one _⟩
    | @insert r s hr ih =>
      rw [Finset.prod_insert hr, Finset.prod_insert hr]
      exact (h r _ _).mul ih
  · exact fun a _ => ⟨0, by simp⟩

theorem globalShiftRowField_bound (τ : K →+* ℂ) (B : R → JetIndex d J × G → ℝ)
    (hB : ∀ r i, 0 ≤ B r i) (h : ∀ r i j, ‖τ (U r i j)‖ ≤ B r i)
    (i j : Λ × ((A × (R → G)) × (R → JetIndex d J))) :
    ‖τ (globalBlocks (fun _ : Λ => globalShiftJointField A U) i j)‖ ≤
      ∏ r, B r (i.2.2 r, i.2.1.2 r) := by
  rw [globalShiftRowField_apply]
  split
  · rw [map_prod, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun r _ => h r _ _)
  · rw [map_zero, norm_zero]
    exact Finset.prod_nonneg fun r _ => hB r _

end Q484.Smooth

import Q484.Smooth.GlobalShiftMain
namespace Q484.Smooth
open Q484.Compression Q484.Upper Q484.Corners
open scoped Kronecker
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6200000

variable {A L Q Λ X F W I P Y : Type} {H : ℕ}

theorem globalShiftBlock_bound {k n : ℕ} [NeZero n] [DecidableEq W] [Fintype F] [DecidableEq X] [Fintype X] [DecidableEq F] [Fintype W]
    (A' : Type) [Fintype A'] [DecidableEq A']
    (fr : W × (Fin k → Fin n) ≃ F) (M : Matrix X F ℂ) (D : Matrix F X ℂ) (u : Fin k → ℤ)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hD : ∀ i j, ‖D i j‖ ≤ C)
    (i j : A' × X) :
    ‖globalShiftBlock A' fr M D u i j‖ ≤ (Fintype.card F : ℝ) * (B * C) := by
  have he : globalShiftBlock A' fr M D u =
      (1 : Matrix A' A' ℂ) ⊗ₖ (M * globalShiftFrequency fr u * D) := by
    unfold globalShiftBlock
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  rw [he]
  change ‖(1 : Matrix A' A' ℂ) i.1 j.1 * (M * globalShiftFrequency fr u * D) i.2 j.2‖ ≤ _
  by_cases h : i.1 = j.1
  · rw [Matrix.one_apply, if_pos h, one_mul, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : F, B * C := by
        refine Finset.sum_le_sum fun z _ => ?_
        obtain ⟨⟨w,x⟩,rfl⟩ := fr.surjective z
        have hc := globalShiftMain_column fr u
          (M.submatrix id (Prod.snd : Unit × F → F)) i.2 () w x
        have hh : (M * globalShiftFrequency fr u) i.2 (fr (w,x)) =
            M i.2 (fr (w,shiftLetters n (-u) x)) := by
          simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply] using hc
        rw [hh, norm_mul]
        exact mul_le_mul (hM _ _) (hD _ _) (norm_nonneg _) hB
      _ = _ := by simp
  · rw [Matrix.one_apply, if_neg h, zero_mul, norm_zero]
    positivity

theorem globalPassiveShift_bound {X₀ : Type} [Fintype X₀] [DecidableEq X₀] {σ T : Type} [Fintype σ] [DecidableEq σ]
    [DecidableEq T] [Fintype T] [Fintype Q] [DecidableEq Q]
    [Fintype Λ] [DecidableEq Λ] [Fintype F] [DecidableEq F]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [DecidableEq P] {k n : ℕ} [NeZero n]
    (full : Finset σ) (m J : ℕ)
    (lab : Λ ≃ (↥full → T) × Q) (fr : W × (Fin k → Fin n) ≃ F)
    (orb : RetainedBox full m J × (↥full → T) ≃ P × Y)
    (row : (Q × X) × P ≃ Fin H) (idx : (Fin k → Fin n) × ((Q × W) × P) ≃ Fin H)
    (rows : X₀ ≃ RetainedBox full m J × X) (M : Matrix X F ℂ) (D : Matrix F X ℂ)
    (S : Finset (Finset (Fin k))) (q : ↥S → Q × W → (↥full → T) → ℂ × (σ → ℂ))
    (u : Fin k → ℤ)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hD : ∀ i j, ‖D i j‖ ≤ C) :
    let E := globalPassiveRow lab orb row
    let R := passiveEquiv (spectatorEquiv orb (Q × W)) idx
    ∀ i j, ‖(passiveTransport (((Equiv.refl Λ).prodCongr rows).trans E) R (globalPassiveCore fr row idx M) *
      selectionAlphabet n S q (spectatorAction (Q × W) (labelAction full m J)) (Sum.inl u) *
      passiveTransport R (((Equiv.refl Λ).prodCongr rows).trans E) (globalPassiveCore fr row idx D.transpose).transpose) i j‖ ≤
      (Fintype.card F : ℝ) * (B * C) := by
  intro E R i j
  let p := (Equiv.refl Λ).prodCongr rows
  have hh := congrArg (fun Z => Matrix.submatrix Z p p)
    (globalPassiveShift full m J lab fr orb row idx M D S q u)
  rw [Spectral.gaugeSubmatrixMul _ (Equiv.refl _) _,
    Spectral.gaugeSubmatrixMul _ (Equiv.refl _) _] at hh
  have hb : ∀ i j, ‖(globalBlocks (fun _ : Λ =>
      globalShiftBlock (RetainedBox full m J) fr M D u)) i j‖ ≤
        (Fintype.card F : ℝ) * (B * C) := by
    rintro ⟨a,x⟩ ⟨b,y⟩
    by_cases h : a = b
    · simpa [globalBlocks, Matrix.blockDiagonal_apply, h] using
        globalShiftBlock_bound (RetainedBox full m J) fr M D u hB hC hM hD x y
    · simp [globalBlocks, Matrix.blockDiagonal_apply, h]
      positivity
  have ht := hb (p i) (p j)
  change ‖((globalBlocks (fun _ : Λ =>
    globalShiftBlock (RetainedBox full m J) fr M D u)).submatrix p p) i j‖ ≤ _ at ht
  rw [← hh] at ht
  exact ht

end
end Q484.Smooth

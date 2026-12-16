import Q484.Corners.Reorder
import Q484.Compression.AssembleGlobal

noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {Λ₀ W₀ : Type} [Fintype Λ₀] [DecidableEq Λ₀] [Fintype W₀] [DecidableEq W₀]

private theorem shift_entry {X Λ W I : Type} [DecidableEq X] [DecidableEq Λ]
    [DecidableEq W] [DecidableEq I] (s : Equiv.Perm I) (i j : X × Λ × W × I) :
    registerShift X (registerShift Λ (insideMatrix W s 1)) i j =
      if i = (j.1,j.2.1,j.2.2.1,s j.2.2.2) then 1 else 0 := by
  rcases i with ⟨x,a,w,i⟩
  rcases j with ⟨y,b,z,j⟩
  by_cases hx : x = y <;> by_cases ha : a = b <;>
    simp [registerShift, insideMatrix, hx, ha]

theorem reorder_shift {X Λ W L : Type} [DecidableEq X] [DecidableEq Λ]
    [DecidableEq W] {N k : ℕ} [NeZero N] (b₀ : (Λ₀ × W₀) ≃ (Λ × W))
    (B : L → (Fin k → Fin N) → Matrix ((X × Λ) × W) ((X × Λ) × W) ℂ)
    (b : Fin k → ℤ) :
    let e := reorderEquiv X (Fin k → Fin N) b₀
    (blockAlphabet N B (.inl b)).submatrix e e =
      registerShift X (registerShift Λ₀ (insideMatrix W₀ (shiftLetters N (-b)) 1)) := by
  intro e
  let p := pairEquiv X (Fin k → Fin N) b₀
  let f := boxEquiv X Λ W (Fin k → Fin N)
  change ((blockAlphabet N B (.inl b)).submatrix f f).submatrix p p = _
  rw [← boxShift_inl_neg B b]
  ext i j
  rw [Matrix.submatrix_apply, shift_entry, shift_entry]
  have he : ((p j).1,(p j).2.1,(p j).2.2.1,shiftLetters N (-b) (p j).2.2.2) =
      p (j.1,j.2.1,j.2.2.1,shiftLetters N (-b) j.2.2.2) := rfl
  simp only [he, p.injective.eq_iff]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : GlobalInputs Ξ X D κ W k m J d₀ N full q)

theorem globalShift_rank (l : Ξ) (b : Fin k → ℤ) (hl : u.letter l = .inl b)
    (b₀ : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W)) (origin : W₀ → Fin k → ℤ)
    (disjoint : Function.Injective (boxPosition (N := N) origin)) :
    letI := u.finΛ
    letI := u.decΛ
    let e := reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b₀
    (u.C.submatrix id e * registerShift (RetainedBox full m J)
      (registerShift Λ₀ (globalMatrix N origin (-b) 1)) * u.R.submatrix e id -
      u.U₀ l).rank * N ≤ Fintype.card X * ∑ r, (b r).natAbs := by
  letI := u.finΛ
  letI := u.decΛ
  let e := reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b₀
  have hu := u.U₀_eq l
  dsimp only at hu ⊢
  rw [hl, ← reorder_mul e, reorder_shift b₀] at hu
  rw [hu, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hc := Matrix.rank_mul_le_left u.R u.C
  rw [u.hrc, Matrix.rank_one] at hc
  have hsize := (Fintype.card_congr e).le.trans (hc.trans u.R.rank_le_card_width)
  refine (Nat.mul_le_mul_right N ((Matrix.rank_mul_le_left _ _).trans
    (Matrix.rank_mul_le_right _ _))).trans ?_
  have hr := register_cross_grid_rank (RetainedBox full m J) Λ₀ origin disjoint (-b) 1
  simp only [Pi.neg_apply, Int.natAbs_neg] at hr
  exact hr.trans (Nat.mul_le_mul_right _ hsize)

end Q484.Corners

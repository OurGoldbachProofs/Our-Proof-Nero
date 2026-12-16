import Q484.Corners.GlobalShift
import Q484.Compression.AssembleCoset
noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {Λ₀ W₀ : Type} [Fintype Λ₀] [DecidableEq Λ₀] [Fintype W₀] [DecidableEq W₀]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : CosetInputs Ξ X D κ W k m J d₀ N full q)

theorem cosetShift_rank (l : Ξ) (b : Fin k → ℤ) (hl : u.letter l = .inl b)
    (b₀ : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W)) (origin : W₀ → Fin k → ℤ)
    (disjoint : Function.Injective (boxPosition (N := N) origin)) :
    letI := u.finΛ
    letI := u.decΛ
    let e := reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b₀
    let T := RetainedBox full m J
    let Y := T × Λ₀ × W₀ × (Fin k → Fin N)
    ∀ (V : Matrix X Y ℂ) (A : Matrix Y X ℂ) (L D : Matrix Y Y ℂ),
    u.C.submatrix id e = V * L → u.R.submatrix e id = D * A →
    L * D = 1 →
    (∀ Z : Matrix (W₀ × (Fin k → Fin N)) (W₀ × (Fin k → Fin N)) ℂ,
      (∀ i j, Z i j ≠ 0 → i.1 = j.1) →
      D * registerShift T (registerShift Λ₀ Z) * L = registerShift T (registerShift Λ₀ Z)) →
    (V * registerShift (RetainedBox full m J)
      (registerShift Λ₀ (globalMatrix N origin (-b) 1)) * A -
      u.U₀ l).rank * N ≤ Fintype.card X * ∑ r, (b r).natAbs := by
  letI := u.finΛ
  letI := u.decΛ
  let e := reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b₀
  have hu := u.U₀_eq l
  dsimp only at hu ⊢
  intro V A L D hL hD hLD hs
  rw [hl, ← reorder_mul e, reorder_shift b₀] at hu
  let Z := insideMatrix W₀ (shiftLetters N (-b)) (1 : ℂ)
  have hz : ∀ i j, Z i j ≠ 0 → i.1 = j.1 := by
    intro i j hij
    by_contra hn
    exact hij (by simp [Z, insideMatrix, Prod.ext_iff, hn])
  let Q := registerShift (RetainedBox full m J) (registerShift Λ₀ Z)
  have hcq : L * Q * D = Q := by
    have ht : L * (D * Q * L) * D = Q := by
      rw [← Matrix.mul_assoc L, ← Matrix.mul_assoc L D, hLD, Matrix.one_mul,
        Matrix.mul_assoc, hLD, Matrix.mul_one]
    rw [hs Z hz] at ht
    exact ht
  have hsimp : u.U₀ l = V * Q * A := by
    rw [hu, hL, hD]
    change V * L * Q * (D * A) = _
    rw [← Matrix.mul_assoc, Matrix.mul_assoc V L, Matrix.mul_assoc V, hcq]
  rw [hsimp, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hc := Matrix.rank_mul_le_left u.R u.C
  rw [u.hrc, Matrix.rank_one] at hc
  have hsize := (Fintype.card_congr e).le.trans (hc.trans u.R.rank_le_card_width)
  refine (Nat.mul_le_mul_right N ((Matrix.rank_mul_le_left _ _).trans
    (Matrix.rank_mul_le_right _ _))).trans ?_
  have hr := register_cross_grid_rank (RetainedBox full m J) Λ₀ origin disjoint (-b) 1
  simp only [Pi.neg_apply, Int.natAbs_neg] at hr
  exact hr.trans (Nat.mul_le_mul_right _ hsize)

end Q484.Corners



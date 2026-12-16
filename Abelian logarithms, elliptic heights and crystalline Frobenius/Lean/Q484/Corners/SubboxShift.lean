import Q484.Corners.CosetShift
import Q484.Corners.SubboxInside
import Q484.Tensor.Rank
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

theorem subboxShift_rank {G : Type} (l : Ξ) (b : Fin k → ℤ) (hl : u.letter l = .inl b)
    (b₀ : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W)) (base : W₀ → Fin k → ℤ)
    (disjoint : Function.Injective (boxPosition (N := N) base))
    (origin : W₀ × (Fin k → Fin N) → G → ℤ) (side : ℕ) (hside : 0 < side) (hsN : side ≤ N)
    (ho : ∀ i j : W₀ × (Fin k → Fin N), i.1 = j.1 → (∀ r, (i.2 r).val / side = (j.2 r).val / side) → origin i = origin j) :
    letI := u.finΛ
    letI := u.decΛ
    let e := reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b₀
    let T := RetainedBox full m J
    let Y := T × Λ₀ × W₀ × (Fin k → Fin N)
    ∀ (V : Matrix X Y ℂ) (A : Matrix Y X ℂ) (L D : Matrix Y Y ℂ),
    u.C.submatrix id e = V * L → u.R.submatrix e id = D * A →
    L * D = 1 →
    (∀ Z : Matrix (W₀ × (Fin k → Fin N)) (W₀ × (Fin k → Fin N)) ℂ,
      (∀ i j, Z i j ≠ 0 → origin i = origin j) →
      D * registerShift T (registerShift Λ₀ Z) * L = registerShift T (registerShift Λ₀ Z)) →
    (V * registerShift (RetainedBox full m J)
      (registerShift Λ₀ (globalMatrix N base (-b) 1)) * A -
      u.U₀ l).rank * side ≤ Fintype.card X * (5 * ∑ r, (b r).natAbs) := by
  letI := u.finΛ
  letI := u.decΛ
  let e := reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b₀
  have hu := u.U₀_eq l
  dsimp only at hu ⊢
  intro V A L D hL hD hLD hs
  rw [hl, ← reorder_mul e, reorder_shift b₀] at hu
  let T := RetainedBox full m J
  let Z := subboxInside W₀ (shiftLetters N (-b)) side (1 : ℂ)
  have hz : ∀ i j, Z i j ≠ 0 → origin i = origin j := by
    intro i j hij
    obtain ⟨hw,hr⟩ := subboxInside_same (shiftLetters N (-b)) side 1 i j hij
    exact ho i j hw hr
  let Q := registerShift (RetainedBox full m J) (registerShift Λ₀ Z)
  have hcq : L * Q * D = Q := by
    have ht : L * (D * Q * L) * D = Q := by
      rw [← Matrix.mul_assoc L, ← Matrix.mul_assoc L D, hLD, Matrix.one_mul,
        Matrix.mul_assoc, hLD, Matrix.mul_one]
    rw [hs Z hz] at ht
    exact ht
  let B := registerShift T (registerShift Λ₀ (insideMatrix W₀ (shiftLetters N (-b)) (1 : ℂ)))
  let M := registerShift T (registerShift Λ₀ (globalMatrix N base (-b) (1 : ℂ)))
  let Y := T × Λ₀ × W₀ × (Fin k → Fin N)
  have hc := Matrix.rank_mul_le_left u.R u.C
  rw [u.hrc, Matrix.rank_one] at hc
  have hsize : Fintype.card Y ≤ Fintype.card X :=
    (Fintype.card_congr e).le.trans (hc.trans u.R.rank_le_card_width)
  have hr := register_cross_grid_rank T Λ₀ base disjoint (-b) 1
  have ht := subboxInside_rank T Λ₀ W₀ N side (-b) 1 hside hsN
  simp only [Pi.neg_apply, Int.natAbs_neg] at hr ht
  have bound (C : Matrix X Y ℂ) (P : Matrix Y Y ℂ) (R : Matrix Y X ℂ) :
      (C * P * R).rank ≤ P.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have eq : V * M * A - u.U₀ l =
      V * (M - B) * A + V * (B - Q) * A + (-(V * L)) * (B - Q) * (D * A) := by
    rw [hu, hL, hD]
    change V * M * A - V * L * B * (D * A) = _
    have he : V * L * Q * (D * A) = V * Q * A := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc V L, Matrix.mul_assoc V, hcq]
    simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, he]
    abel
  change (V * M * A - u.U₀ l).rank * side ≤ _
  rw [eq]
  refine (Nat.mul_le_mul_right side ((rankSumBound _ _).trans
    (Nat.add_le_add ((rankSumBound _ _).trans
      (Nat.add_le_add (bound _ _ _) (bound _ _ _))) (bound _ _ _)))).trans ?_
  rw [Nat.add_mul, Nat.add_mul]
  refine (Nat.add_le_add (Nat.add_le_add ((Nat.mul_le_mul_left _ hsN).trans hr) ht) ht).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ hsize)
  change Fintype.card Y * _ + Fintype.card Y * _ + Fintype.card Y * _ ≤ _
  exact le_of_eq (by ring)

end Q484.Corners

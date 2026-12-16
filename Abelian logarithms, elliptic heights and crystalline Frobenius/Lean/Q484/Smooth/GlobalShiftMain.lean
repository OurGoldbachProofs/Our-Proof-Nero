import Q484.Smooth.GlobalPassiveShiftRows
import Q484.Smooth.GlobalShiftBoundary
import Q484.Compression.Columns

namespace Q484.Smooth
open Q484.Compression Q484.Corners
open scoped Kronecker

variable {A X F W : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    [Fintype F] [DecidableEq F] [Fintype W] [DecidableEq W] {k N : ℕ} [NeZero N]

theorem globalShiftMain_cross (u : Fin k → ℤ) :
    (crossingRows N (-u)).card ≤ N^(k-1) * ∑ i, (u i).natAbs := by
  have hr := crossingRows_card N (-u)
  rw [Fintype.card_coe] at hr
  apply Nat.le_of_mul_le_mul_right _ (NeZero.pos N)
  refine hr.trans ?_
  cases k with
  | zero => simp
  | succ k =>
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.add_sub_cancel, pow_succ,
      Pi.neg_apply, Int.natAbs_neg]
    exact le_of_eq (by ring)

theorem globalShiftMain_column (fr : W × (Fin k → Fin N) ≃ F) (u : Fin k → ℤ)
    (C : Matrix X (A × F) ℂ) (i : X) (a : A) (w : W) (x : Fin k → Fin N) :
    (C * ((1 : Matrix A A ℂ) ⊗ₖ globalShiftFrequency fr u)) i (a,fr (w,x)) =
      C i (a,fr (w,shiftLetters N (-u) x)) := by
  have h := insideMatrix_neg_eq_blockShiftLetter (W := W) (N := N) u
  have he (y : F) : globalShiftFrequency fr u y (fr (w,x)) =
      if y = fr (w,shiftLetters N (-u) x) then 1 else 0 := by
    obtain ⟨v,rfl⟩ := fr.surjective y
    simp [globalShiftFrequency, ← h, insideMatrix]
  rw [Matrix.mul_apply, Finset.sum_eq_single (a,fr (w,shiftLetters N (-u) x))]
  · change C i (a,fr (w,shiftLetters N (-u) x)) * ((1 : Matrix A A ℂ) a a *
      globalShiftFrequency fr u (fr (w,shiftLetters N (-u) x)) (fr (w,x))) = _
    rw [he]
    simp
  · rintro ⟨a',y⟩ _ hne
    change C i (a',y) * ((1 : Matrix A A ℂ) a' a * globalShiftFrequency fr u y (fr (w,x))) = 0
    rw [he]
    by_cases ha : a' = a
    · subst a'
      have hy : y ≠ fr (w,shiftLetters N (-u) x) := fun h => hne (by rw [h])
      simp [hy]
    · simp [Matrix.one_apply, ha]
  · simp

theorem globalShiftMain_rank (fr : W × (Fin k → Fin N) ≃ F) (u : Fin k → ℤ)
    (M : Matrix X F ℂ) (D : Matrix F X ℂ) (hMD : M * D = 1)
    (Z : Matrix (A × X) (A × X) ℂ)
    (hc : ∀ i a w x, x ∉ crossingRows N (-u) →
      (Z * ((1 : Matrix A A ℂ) ⊗ₖ M)) i (a,fr (w,x)) =
        ((1 : Matrix A A ℂ) ⊗ₖ M) i (a,fr (w,shiftLetters N (-u) x))) :
    (Z - globalShiftBlock A fr M D u).rank ≤
      Fintype.card A * (Fintype.card W * (N^(k-1) * ∑ i, (u i).natAbs)) := by
  let C := (1 : Matrix A A ℂ) ⊗ₖ M
  let R := (1 : Matrix A A ℂ) ⊗ₖ D
  let P := (1 : Matrix A A ℂ) ⊗ₖ globalShiftFrequency fr u
  have hr : C * R = 1 := by
    exact kron_retraction (1 : Matrix A A ℂ) 1 D M (Matrix.one_mul _) hMD
  have he : Z - globalShiftBlock A fr M D u = (Z * C - C * P) * R := by
    rw [Matrix.sub_mul, Matrix.mul_assoc Z C R, hr, Matrix.mul_one]
    rfl
  rw [he]
  let bad := (Finset.univ : Finset A) ×ˢ ((Finset.univ : Finset W) ×ˢ crossingRows N (-u))
  let p := (Equiv.refl A).prodCongr fr
  refine (Matrix.rank_mul_le_left _ _).trans ((rank_sub_le_bad_card _ _
    (bad.map p.toEmbedding) ?_).trans ?_)
  · intro j hj i
    obtain ⟨⟨a,w,x⟩,rfl⟩ := p.surjective j
    have hx : x ∉ crossingRows N (-u) := by
      intro h
      exact hj (Finset.mem_map.mpr ⟨(a,w,x),by simp [bad,h],rfl⟩)
    exact (hc i a w x hx).trans (globalShiftMain_column fr u C i a w x).symm
  · simp only [bad, Finset.card_map, Finset.card_product, Finset.card_univ]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (globalShiftMain_cross u))

end Q484.Smooth

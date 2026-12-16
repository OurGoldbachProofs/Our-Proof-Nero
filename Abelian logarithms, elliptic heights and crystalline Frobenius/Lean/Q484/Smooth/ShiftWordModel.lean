import Q484.Smooth.WordSplit
import Q484.Smooth.WaveLiftRank
import Q484.Smooth.ColumnBoundary

namespace Q484.Smooth
open Q484.Compression

set_option maxHeartbeats 1200000 in
theorem shiftWordModel {H m N s : ℕ} [NeZero N] {Y F : Fin m → Type*}
    {I K S : Type*} [Field K] [Fintype I] [DecidableEq I]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    [∀ j, Fintype (F j)] [∀ j, DecidableEq (F j)]
    (e : I ≃ Fin H × (∀ j, Y j)) (f : ∀ j, Fin N ↪ F j)
    (A : ∀ j, Matrix (Y j) (F j) ℂ) (D : ∀ j, Matrix (F j) (Y j) ℂ)
    (hda : ∀ j, D j * A j = 1) (had : ∀ j, A j * D j = 1)
    (t : Fin (m*s) × Bool) (u : ℤ) (E : ∀ j, Matrix (Y j) (Y j) ℂ)
    (hi : ∀ j, j ≠ gridActive t → E j = 1)
    (he : ∀ j, j = gridActive t → ∀ i k : Fin N, (k.val : ℤ) = (i.val : ℤ) - u →
      ∀ y, (E j * (A j).submatrix id (f j)) y i = A j y (f j k))
    (σ : K →+* ℂ) (Z : S → Matrix I I K)
    (P L ε : S → Matrix I I ℂ) (w : List S) (B δ : ℝ)
    (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hs : ∀ a, (Z a).map σ = P a + L a + ε a)
    (ha : ∀ a i j, ‖P a i j‖ ≤ B)
    (hb : ∀ a i j, ‖P a i j + ε a i j‖ ≤ B)
    (herr : ∀ a i j, ‖ε a i j‖ ≤ δ) (r : ℕ)
    (hr : (distinguishedLift e (piMatrix E) - (w.map P).prod).rank ≤ r) :
    ∃ M : Matrix I I ℂ,
      (distinguishedLift e (piMatrix (waveTerm f A D t u)) - M).rank ≤
        H * (∑ j, ((if j = gridActive t then u.natAbs else 0) + (Fintype.card (Y j) - N)) *
          ∏ k ∈ Finset.univ.erase j, Fintype.card (Y k)) + r + (w.map fun a => (L a).rank).sum ∧
      ∀ i j, ‖M i j - σ ((w.map Z).prod i j)‖ ≤
        (Fintype.card I : ℝ)^w.length * (w.length + 1 : ℕ) * B^w.length * δ := by
  obtain ⟨M,hm,hz⟩ := wordSplit σ Z P L ε w B δ hB hδ hs ha hb herr
  refine ⟨M,?_,fun i j => by rw [norm_sub_rev]; exact hz i j⟩
  have h := waveLiftRank e f A D hda had t u E hi u.natAbs
    (fun j hj => columnBoundary_rank (E j) ((A j).submatrix id (f j)) u (he j hj))
  have hneg (X : Matrix I I ℂ) : (-X).rank ≤ X.rank := by
    simpa only [neg_mul, Matrix.one_mul] using Matrix.rank_mul_le_right (-1 : Matrix I I ℂ) X
  have hh := (Tensor.rankSumBound _ _).trans (Nat.add_le_add h hr)
  rw [sub_add_sub_cancel] at hh
  have hlast := (Tensor.rankSumBound _ _).trans (Nat.add_le_add hh ((hneg _).trans hm))
  rw [neg_sub, sub_add_sub_cancel] at hlast
  exact hlast

end Q484.Smooth

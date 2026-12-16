import Q484.Smooth.FullTransfer
import Q484.Smooth.OrbitRank
import Q484.Smooth.WordSplit

namespace Q484.Smooth
open Q484.Compression

set_option maxHeartbeats 1500000 in
theorem orbitWord {H m N s : ℕ} [NeZero N] {Y F I K S V : Type*} [AddCommGroup V]
    [Field K] [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    [Fintype F] [DecidableEq F]
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (hda : D * A = 1) (T : V → Matrix Y Y ℂ) (hT : ∀ x y, T (x+y) = T x * T y) (p : (Fin m → ℤ) →+ V) (y₀ : Y → ℂ)
    (hA : ∀ y i, A y (f i) = (T (p (fun r => (i r).val))).mulVec y₀ y)
    (t : Fin (m*s) × Bool) (u : ℤ)
    (σ : K →+* ℂ) (Z : S → Matrix I I K)
    (P L ε : S → Matrix I I ℂ) (w : List S) (B δ : ℝ)
    (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hs : ∀ l, (Z l).map σ = P l + L l + ε l)
    (ha : ∀ l i j, ‖P l i j‖ ≤ B)
    (hb : ∀ l i j, ‖P l i j + ε l i j‖ ≤ B)
    (herr : ∀ l i j, ‖ε l i j‖ ≤ δ) (r : ℕ)
    (hr : (distinguishedLift e (T (p (-(Pi.single (gridActive t) u)))) -
      (w.map P).prod).rank * N ≤ r) :
    ∃ M : Matrix I I ℂ,
      (distinguishedLift e (fullWaveTerm f A D t u) - M).rank * N ≤
        H * (Fintype.card (Fin m → Fin N) * u.natAbs +
          (Fintype.card Y - Fintype.card (Fin m → Fin N)) * N) +
          r + (w.map fun l => (L l).rank).sum * N ∧
      ∀ i j, ‖M i j - σ ((w.map Z).prod i j)‖ ≤
        (Fintype.card I : ℝ)^w.length * (w.length + 1 : ℕ) * B^w.length * δ := by
  obtain ⟨M,hm,hz⟩ := wordSplit σ Z P L ε w B δ hB hδ hs ha hb herr
  refine ⟨M,?_,fun i j => by rw [norm_sub_rev]; exact hz i j⟩
  have h := orbitColumn_rank T hT p y₀ (Pi.single (gridActive t) u) f A D hda hA
  have hsum : (∑ j, ((Pi.single (gridActive t) u : Fin m → ℤ) j).natAbs) = u.natAbs := by
    rw [Finset.sum_eq_single (gridActive t)]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [hsum] at h
  have hl := distinguishedLift_rank_sub e (fullWaveTerm f A D t u)
    (T (p (-(Pi.single (gridActive t) u))))
  have h1 := Nat.mul_le_mul_right N hl
  rw [Nat.mul_assoc] at h1
  have h2 := h1.trans (Nat.mul_le_mul_left H h)
  have hneg (X : Matrix I I ℂ) : (-X).rank ≤ X.rank := by
    simpa only [neg_mul, Matrix.one_mul] using Matrix.rank_mul_le_right (-1 : Matrix I I ℂ) X
  have tri (X Y Z : Matrix I I ℂ) :
      (X-Z).rank * N ≤ (X-Y).rank * N + (Y-Z).rank * N := by
    have ht := Nat.mul_le_mul_right N (Tensor.rankSumBound (X-Y) (Y-Z))
    rwa [sub_add_sub_cancel, Nat.add_mul] at ht
  have h3 := (tri _ _ _).trans (Nat.add_le_add h2 hr)
  have h4 := Nat.mul_le_mul_right N ((hneg _).trans hm)
  rw [neg_sub] at h4
  exact (tri _ _ _).trans (Nat.add_le_add h3 h4)

end Q484.Smooth


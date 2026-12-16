import Q484.Smooth.PassiveTransport
import Q484.Spectral.ReindexGauge

namespace Q484.Corners
open Q484.Smooth Q484.Compression Q484.Spectral

variable {H : ℕ} {I J Y L : Type*}

/-- The same auxiliary permutation is used throughout a single digit word. -/
def readoutPerm (e : I ≃ Fin H × Y) (p : Equiv.Perm (Fin H)) : Equiv.Perm I :=
  (e.trans (Equiv.prodCongr p (Equiv.refl Y))).trans e.symm

theorem passiveInverse (p : Equiv.Perm (Fin H))
    (U V : Matrix (Fin H) (Fin H) ℂ) (huv : U * V = 1) (hvu : V * U = 1) :
    U.submatrix p id * V.submatrix id p = 1 ∧
    V.submatrix id p * U.submatrix p id = 1 := by
  constructor
  · change (U * V).submatrix p p = 1
    rw [huv]
    ext i j
    simp [Matrix.one_apply]
  · rw [← gaugeSubmatrixMul id p id V U, hvu]
    rfl

variable (e : I ≃ Fin H × Y) (f : J ≃ Fin H × Y) (p : Equiv.Perm (Fin H))

theorem passiveReadout [DecidableEq Y] [Fintype J]
    (U V : Matrix (Fin H) (Fin H) ℂ) (P : Matrix J J ℂ) :
    passiveTransport e f (U.submatrix p id) * P * passiveTransport f e (V.submatrix id p) =
      (passiveTransport e f U * P * passiveTransport f e V).submatrix
        (readoutPerm e p) (readoutPerm e p) := by
  have aux (i : I) : e (readoutPerm e p i) = (p (e i).1, (e i).2) :=
    e.apply_symm_apply _
  have hC : passiveTransport e f (U.submatrix p id) =
      (passiveTransport e f U).submatrix (readoutPerm e p) id := by
    ext i j
    change U (p (e i).1) (f j).1 * (1 : Matrix Y Y ℂ) (e i).2 (f j).2 =
      U (e (readoutPerm e p i)).1 (f j).1 *
        (1 : Matrix Y Y ℂ) (e (readoutPerm e p i)).2 (f j).2
    rw [aux i]
  have hD : passiveTransport f e (V.submatrix id p) =
      (passiveTransport f e V).submatrix id (readoutPerm e p) := by
    ext i j
    change V (f i).1 (p (e j).1) * (1 : Matrix Y Y ℂ) (f i).2 (e j).2 =
      V (f i).1 (e (readoutPerm e p j)).1 *
        (1 : Matrix Y Y ℂ) (f i).2 (e (readoutPerm e p j)).2
    rw [aux j]
  rw [hC, hD]
  rfl

theorem readoutLift (A : Matrix Y Y ℂ) :
    (distinguishedLift e A).submatrix (readoutPerm e p) (readoutPerm e p) =
      distinguishedLift e A := by
  ext i j
  change (1 : Matrix (Fin H) (Fin H) ℂ) (e (readoutPerm e p i)).1
      (e (readoutPerm e p j)).1 * A (e (readoutPerm e p i)).2 (e (readoutPerm e p j)).2 =
    (1 : Matrix (Fin H) (Fin H) ℂ) (e i).1 (e j).1 * A (e i).2 (e j).2
  simp [readoutPerm, Matrix.one_apply]

variable [Fintype I] [DecidableEq I]

theorem readoutWord (M : L → Matrix I I ℂ) (w : List L) :
    (w.map fun a => (M a).submatrix (readoutPerm e p) (readoutPerm e p)).prod =
      (w.map M).prod.submatrix (readoutPerm e p) (readoutPerm e p) := by
  induction w with
  | nil =>
    ext i j
    simp [Matrix.one_apply]
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    exact (gaugeSubmatrixMul _ (readoutPerm e p) _ _ _).symm

theorem readoutWordRank (M : L → Matrix I I ℂ) (w : List L) (A : Matrix Y Y ℂ) :
    (distinguishedLift e A -
      (w.map fun a => (M a).submatrix (readoutPerm e p) (readoutPerm e p)).prod).rank =
      (distinguishedLift e A - (w.map M).prod).rank := by
  rw [readoutWord]
  have h := gaugeRank_reindex (readoutPerm e p) (distinguishedLift e A - (w.map M).prod)
  change ((distinguishedLift e A).submatrix (readoutPerm e p) (readoutPerm e p) -
    (w.map M).prod.submatrix (readoutPerm e p) (readoutPerm e p)).rank = _ at h
  rw [readoutLift] at h
  exact h

end Q484.Corners

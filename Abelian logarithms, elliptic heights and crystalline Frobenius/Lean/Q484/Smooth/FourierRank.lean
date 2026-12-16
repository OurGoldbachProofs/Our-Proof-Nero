import Q484.Smooth.FourierMode
import Q484.Smooth.GlobalShiftCommute
import Q484.Compression.Columns

namespace Q484.Smooth
open Q484.Compression Q484.Corners
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4500000
variable {T Y X W ι : Type} [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
  [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] {k N : ℕ} [NeZero N]
  (U : Matrix X (T × Y × W × (Fin k → Fin N)) ℂ)
  (bad : Finset (Fin k → Fin N))

theorem fourierColumn (u : Fin k → ℤ) (i : X) (a : T) (y : Y) (w : W)
    (x : Fin k → Fin N) (hx : x ∉ bad) :
    (U * registerShift T (registerShift Y (fourierMode W (fun z => z ∈ bad) u)))
      i (a,y,w,x) = U i (a,y,w,shiftLetters N (-u) x) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a,y,w,shiftLetters N (-u) x)]
  · simp [registerShift, fourierMode_apply W (fun z => z ∈ bad) u _ (w,x) hx]
  · rintro ⟨t,b,z⟩ _ hne
    by_cases ht : t = a
    · subst t
      by_cases hb : b = y
      · subst b
        have hz : z ≠ (w,shiftLetters N (-u) x) := fun h => hne (by rw [h])
        simp [registerShift, fourierMode_apply W (fun z => z ∈ bad) u z (w,x) hx, hz]
      · simp [registerShift,hb]
    · simp [registerShift,ht]
  · simp

theorem fourierRank (R : Matrix (T × Y × W × (Fin k → Fin N)) X ℂ)
    (h : U * R = 1) (Z : Matrix X X ℂ) (s : Finset ι) (c : ι → ℂ) (u : ι → Fin k → ℤ)
    (hc : ∀ i a y w x, x ∉ bad → (Z * U) i (a,y,w,x) =
      ∑ j ∈ s, c j * U i (a,y,w,shiftLetters N (-(u j)) x)) :
    (Z - U * registerShift T (registerShift Y
      (∑ j ∈ s, c j • fourierMode W (fun z => z ∈ bad) (u j))) * R).rank ≤
      Fintype.card T * (Fintype.card Y * (Fintype.card W * bad.card)) := by
  let A := registerShift T (registerShift Y
      (∑ j ∈ s, c j • fourierMode W (fun z => z ∈ bad) (u j)))
  have hA : A = ∑ j ∈ s, c j • registerShift T
      (registerShift Y (fourierMode W (fun z => z ∈ bad) (u j))) := by
    ext ⟨a,b,v⟩ ⟨t,y,w⟩ : 1
    by_cases ha : a = t <;> by_cases hb : b = y <;>
      simp [A,registerShift,ha,hb,Matrix.sum_apply]
  have he : Z - U * A * R = (Z * U - U * A) * R := by
    rw [Matrix.sub_mul, Matrix.mul_assoc Z U R,h,Matrix.mul_one]
  change (Z - U * A * R).rank ≤ _
  rw [he]
  let B := (Finset.univ : Finset T) ×ˢ ((Finset.univ : Finset Y) ×ˢ
    ((Finset.univ : Finset W) ×ˢ bad))
  refine (Matrix.rank_mul_le_left _ _).trans ((rank_sub_le_bad_card _ _ B ?_).trans ?_)
  · rintro ⟨a,y,w,x⟩ hj i
    have hx : x ∉ bad := by simpa [B] using hj
    rw [hc i a y w x hx, hA, Matrix.mul_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, fourierColumn U bad (u j) i a y w x hx]
  · simp [B]

end Q484.Smooth


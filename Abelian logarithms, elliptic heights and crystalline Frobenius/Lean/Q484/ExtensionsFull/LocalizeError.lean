import Q484.Smooth.FourierOuter
import Q484.Smooth.FourierRank
import Q484.Smooth.FourierBoundary
import Q484.Tensor.Rank
namespace Q484.ExtensionsFull
open Q484.Smooth
open Q484.Compression Q484.Corners Q484.Tensor
open scoped Classical
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4096
variable {T Y X W F ι : Type} [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
  [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype F] [DecidableEq F]
  {k N : ℕ} [NeZero N]

theorem localized_error (g : W × (Fin k → Fin N) ≃ F)
    (U : Matrix X (T × Y × F) ℂ) (R : Matrix (T × Y × F) X ℂ)
    (C D : Matrix T T ℂ) (h : C * D = 1)
    (hUR : U * R = 1) (hRU : R * U = 1)
    (Z Z₀ L₀ E₀ : Matrix X X ℂ) (hZ : Z₀ = Z + L₀ + E₀)
    (r side L : ℕ) (hp : 0 < side) (hs : side ≤ N)
    (hL : 4 * r^3 * L₀.rank ≤ Fintype.card X) (hb : 4 * r^3 * (4*k*L) ≤ side)
    (mat : Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ)
    (hc : ∀ i a y w x, x ∉ fourierBad N side L →
       (Z * U.submatrix id ((Equiv.refl T).prodCongr ((Equiv.refl Y).prodCongr g))) i (a,y,w,x) =
       (U.submatrix id ((Equiv.refl T).prodCongr ((Equiv.refl Y).prodCongr g)) *
         registerShift T (registerShift Y mat)) i (a,y,w,x)) :
    let f := (Equiv.refl T).prodCongr ((Equiv.refl Y).prodCongr g)
    let V := (U * Matrix.blockDiagonal (fun _ : Y × F => C)).submatrix id f
    let A := (Matrix.blockDiagonal (fun _ : Y × F => D) * R).submatrix f id
    ∃ B : Matrix X X ℂ, Z₀ - V * registerShift T (registerShift Y mat) * A = B + E₀ ∧
      2 * r^3 * B.rank ≤ Fintype.card X := by
  intro f V A
  let P := U.submatrix id f * registerShift T (registerShift Y mat) * R.submatrix f id
  have hP : V * registerShift T (registerShift Y mat) * A = P :=
    fourier_outer ((Equiv.refl Y).prodCongr g) U R C D h _
  refine ⟨Z - P + L₀, by rw [hP,hZ]; abel, ?_⟩
  have hr : (Z - P).rank ≤ Fintype.card T * (Fintype.card Y *
      (Fintype.card W * (fourierBad N side L (k := k)).card)) :=
    by
      let bad := fourierBad N side L (k := k)
      let B := (Finset.univ : Finset T) ×ˢ ((Finset.univ : Finset Y) ×ˢ
        ((Finset.univ : Finset W) ×ˢ bad))
      have he : Z - P = (Z * U.submatrix id f -
          U.submatrix id f * registerShift T (registerShift Y mat)) * R.submatrix f id := by
        unfold P
        rw [Matrix.sub_mul, Matrix.mul_assoc Z, fourier_reorder ((Equiv.refl Y).prodCongr g) U R hUR, Matrix.mul_one]
      rw [he]
      refine (Matrix.rank_mul_le_left _ _).trans ((rank_sub_le_bad_card _ _ B ?_).trans ?_)
      · rintro ⟨a,y,w,x⟩ hj i
        exact hc i a y w x (by simpa [B,bad] using hj)
      · simp [B,bad]
  have hd := (Matrix.rank_mul_le_left R U).trans R.rank_le_card_width
  rw [hRU,Matrix.rank_one, ← Fintype.card_congr f] at hd
  simp only [Fintype.card_prod] at hd
  have hm : 4 * r^3 * (Z - P).rank ≤ Fintype.card X := by
    apply Nat.le_of_mul_le_mul_right _ hp
    have hx := fourierBad_card k N side L hp hs
    rw [Fintype.card_coe] at hx
    calc
      _ ≤ 4 * r^3 * (Fintype.card T * (Fintype.card Y *
          (Fintype.card W * (fourierBad N side L (k := k)).card))) * side := by gcongr
      _ = 4 * r^3 * (Fintype.card T * (Fintype.card Y *
          (Fintype.card W * ((fourierBad N side L (k := k)).card * side)))) := by ring
      _ ≤ 4 * r^3 * (Fintype.card T * (Fintype.card Y *
          (Fintype.card W * (Fintype.card (Fin k → Fin N) * 4 * k * L)))) := by gcongr
      _ = Fintype.card T * (Fintype.card Y * (Fintype.card W * Fintype.card (Fin k → Fin N))) *
          (4 * r^3 * (4*k*L)) := by ring
      _ ≤ _ := Nat.mul_le_mul hd hb
  refine (Nat.mul_le_mul_left _ (rankSumBound _ _)).trans ?_
  nlinarith only [hm,hL]

end Q484.ExtensionsFull


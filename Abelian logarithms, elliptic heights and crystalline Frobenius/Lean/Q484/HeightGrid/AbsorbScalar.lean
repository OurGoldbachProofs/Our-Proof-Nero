import Q484.HeightGrid.SeriesCut

namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout
noncomputable section
variable {I J K : Type} [NormedField K] [CharZero K] [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

def absorbScalar (r : ℕ) (x : K) (P : Word I J r → K) (w : Word I J r) : K :=
  P w + if w = (fun _ => .scalar) then
    x - ∑ u, P u * pureCoordinates (2*r) (direction I J K) u else 0

theorem absorbScalar_eq (r : ℕ) (x : K) (P : Word I J r → K) :
    x = ∑ w, absorbScalar r x P w * pureCoordinates (2*r) (direction I J K) w := by
  have h : pureCoordinates (2*r) (direction I J K) (fun _ => .scalar) = 1 := by
    simp [pureCoordinates,direction,rawFrame]
  simp only [absorbScalar, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, h, mul_one]
  ring

theorem absorbScalar_error (r : ℕ) (x : K) (P : Word I J r → K)
    (ultra : ∀ y z : K, ‖y+z‖ ≤ max ‖y‖ ‖z‖) {δ : ℝ}
    (hx : ‖x - ∑ w, P w * pureCoordinates (2*r) (direction I J K) w‖ ≤ δ)
    (w : Word I J r) (z : K) (hp : ‖P w - z‖ ≤ δ) :
    ‖absorbScalar r x P w - z‖ ≤ δ := by
  unfold absorbScalar
  rw [add_sub_right_comm]
  refine (ultra _ _).trans (max_le hp ?_)
  split
  · exact hx
  · rw [norm_zero]
    exact (norm_nonneg _).trans hp

theorem absorbScalar_bound (r : ℕ) (x : K) (P : Word I J r → K)
    (ultra : ∀ y z : K, ‖y+z‖ ≤ max ‖y‖ ‖z‖) {δ B : ℝ}
    (hx : ‖x - ∑ w, P w * pureCoordinates (2*r) (direction I J K) w‖ ≤ δ)
    (hd : δ ≤ B) (hb : 0 ≤ B) (hp : ∀ w, ‖P w‖ ≤ B) :
    ‖x‖ ≤ B := by
  have h := original_bound r P ultra hb hp
  exact (le_of_eq (congrArg norm (sub_add_cancel x _).symm)).trans
    ((ultra _ _).trans (max_le (hx.trans hd) h))

end
end Q484.HeightGrid

import LebBase
open Real MeasureTheory Filter
open scoped Real BigOperators
noncomputable section
namespace Leb
theorem cheb_angle_bounds {n : ℕ} (j : Fin n) :
    0 < angle n j ∧ angle n j < π ∧ 1 ≤ (n:ℝ)*angle n j ∧
      1 ≤ (n:ℝ)*(π-angle n j) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hj : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
  have hp : 0 ≤ (j.val:ℝ) := by positivity
  have he : (n:ℝ)*angle n j = ((j.val:ℝ) + 1/2)*π := by
    unfold angle
    field_simp
  have h1 : 1 ≤ (n:ℝ)*angle n j := by nlinarith [Real.pi_gt_three, mul_nonneg hp pi_pos.le]
  have h2 : 1 ≤ (n:ℝ)*(π-angle n j) := by nlinarith [Real.pi_gt_three,mul_le_mul_of_nonneg_right hj pi_pos.le]
  exact ⟨by nlinarith,by nlinarith,h1,h2⟩

def chebLeading (n : ℕ) : ℝ := 4 / π * log n + π * constant / 2

theorem cheb_single_bound {N θ A B L U V : ℝ} (hn : 0 < N)
    (ht : 0 < θ) (hp : θ < π) (ha : 0 ≤ A)
    (hL : |L - (2/π * log (N*θ) + π * constant / 4)| ≤ A/(N*θ))
    (hU : |U - (2/π * log (N*(π-θ)) + π * constant / 4)| ≤ A/(N*(π-θ)))
    (hV : |V + (2/π)*log (θ*(π-θ))| *sin θ ≤ B/N) :
    |sin θ / N * (V + L + U) - sin θ / N * (4 / π * log N + π * constant / 2)| ≤
      (B+2*A) / N^2 := by
  have hs := (sin_pos_of_pos_of_lt_pi ht hp).le
  have hd := sub_pos.mpr hp
  have rem (t W : ℝ) (ht' : 0 < t) (s : sin θ ≤ t)
      (h : |W - (2/π * log (N*t) + π * constant / 4)| ≤ A/(N*t)) :
      |(W - (2/π * log (N*t) + π * constant / 4))*sin θ| ≤ A/N := by
    rw [abs_mul,abs_of_nonneg hs]
    refine (mul_le_mul h s hs (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  have left := rem θ L ht (sin_le ht.le) hL
  have right := rem (π-θ) U hd (by simpa using sin_le hd.le) hU
  rw [log_mul hn.ne' ht.ne'] at left
  rw [log_mul hn.ne' hd.ne'] at right
  rw [log_mul ht.ne' hd.ne'] at hV
  rw [← abs_of_nonneg hs, ← abs_mul] at hV
  rw [show sin θ / N * (V + L + U) - sin θ / N * (4 / π * log N + π * constant / 2) =
    ((V + L + U - (4 / π * log N + π * constant / 2))*sin θ)/N by ring,
    abs_div,abs_of_pos hn, sq, ← div_div]
  apply div_le_div_of_nonneg_right _ hn.le
  rw [add_div,mul_div_assoc (2:ℝ) A N,show (4:ℝ)/π = 2*(2/π) by ring]
  rw [abs_le] at left right hV ⊢
  constructor <;> linarith [left.1,left.2,right.1,right.2,hV.1,hV.2]


theorem cheb_sum_bound {D E : ℝ} (hE : 0 ≤ E)
    {n : ℕ} (hn : 1 ≤ n) (I : Fin n → ℝ)
    (each : ∀ j, |I j - sin (angle n j) / n * chebLeading n| ≤ D / (n:ℝ)^2)
    (trig : |(∑ j : Fin n, sin (angle n j))/(n:ℝ) - 2/π| ≤ E/(n:ℝ)^2) :
    |(∑ j, I j) - mainTerm n| ≤
       (D + E * (4/π + |π * constant / 2|))/(n:ℝ) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  have lead : |chebLeading n| ≤ (4/π + |π * constant / 2|)*n := by
    unfold chebLeading
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 4/π) (log_nonneg h1)),add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos h0]) (by positivity))
      (le_mul_of_one_le_right (abs_nonneg _) h1)
  have error := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j))
  rw [Finset.sum_sub_distrib,← Finset.sum_mul, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at error
  have he : mainTerm n = (2/π)*chebLeading n := by
    unfold mainTerm chebLeading
    field_simp
    ring
  rw [he]
  refine (abs_sub_le _ _ _).trans (add_le_add error (show _ ≤ E/(n:ℝ)^2 * ((4/π + |π * constant / 2|)*n) from ?_) |>.trans ?_)
  · rw [← sub_mul,abs_mul]
    exact mul_le_mul trig lead (abs_nonneg _) (by positivity)
  · exact le_of_eq (by field_simp)
end Leb

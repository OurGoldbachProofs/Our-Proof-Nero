import Q484.Stopping.Cofactor
import Q484.Criterion.GramDet

namespace Q484.Criterion
open Matrix Q484.Stopping
set_option maxHeartbeats 1200000

private theorem entry_mul_bound {I J : Type} [Fintype I] (A : Matrix J I ℂ) (z : I → ℂ)
    {B M : ℝ} (hB : 0 ≤ B) (ha : ∀ i j, ‖A i j‖ ≤ B) (hz : ∀ i, ‖z i‖ ≤ M) (j : J) :
    ‖(A *ᵥ z) j‖ ≤ Fintype.card I * (B * M) := by
  change ‖∑ i, A j i * z i‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i, ‖A j i * z i‖ ≤ B * M := by
    intro i
    rw [norm_mul]
    exact mul_le_mul (ha j i) (hz i) (norm_nonneg _) hB
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem gram_coordinates {I : Type} [Fintype I] [DecidableEq I] {w : ℕ}
    (A : Matrix I (Fin w) ℤ) (R : Matrix (Fin w) I ℤ) (h : R * A = 1)
    (H : ℕ) (ha : ∀ i j, |A i j| ≤ (H : ℤ))
    (z : Fin w → ℂ) (x : I → ℂ) (ε : ℝ)
    (hx : ‖x - (fun i => ∑ j, (A i j : ℂ) * z j)‖ ≤ ε) (j : Fin w) :
    ‖z j‖ ≤ w * ((w.factorial * (((Fintype.card I * (H * H) : ℕ) : ℝ) + 1)^w) *
      (Fintype.card I * ((H : ℝ) * (‖x‖ + ε)))) := by
  have hgram : ∀ i j, ((A.transpose * A) i j).natAbs ≤ Fintype.card I * (H * H) := by
    intro i l
    have hbound : |(A.transpose * A) i l| ≤
        ((Fintype.card I * (H * H) : ℕ) : ℤ) := by
      rw [Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hb : ∀ a, |A.transpose i a * A a l| ≤ (H : ℤ) * H := by
        intro a
        rw [abs_mul]
        exact mul_le_mul (ha a i) (ha a l) (abs_nonneg _) (by positivity)
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => hb a)
    rw [← Int.natCast_natAbs] at hbound
    exact_mod_cast hbound
  obtain ⟨hd,hco⟩ := pivot_cofactor_bounds _ _ (gram_det A R h) hgram
  let C := A.map (Int.castRingHom ℂ)
  have hx' : ‖C *ᵥ z‖ ≤ ‖x‖ + ε := by
    have ht : ‖x - C *ᵥ z‖ ≤ ε := hx
    calc
      _ = ‖x - (x - C *ᵥ z)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl ht)
  have hc : ∀ i l, ‖C.transpose i l‖ ≤ (H : ℝ) := by
    intro i l
    change ‖(A l i : ℂ)‖ ≤ _
    rw [Complex.norm_intCast]
    exact_mod_cast ha l i
  have he := entry_mul_bound C.transpose (C *ᵥ z) (by positivity : (0:ℝ) ≤ H) hc
    (fun i => (norm_le_pi_norm _ i).trans hx')
  have hu := entry_mul_bound _ _ (by positivity : (0:ℝ) ≤
    (w.factorial : ℝ) * (((Fintype.card I * (H * H) : ℕ) : ℝ) + 1)^w) hco he j
  have eq : C.transpose * C = (A.transpose * A).map (Int.castRingHom ℂ) := by
    rw [Matrix.map_mul]
    rfl
  rw [Matrix.mulVec_mulVec z, eq, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, norm_smul, Fintype.card_fin] at hu
  exact (le_mul_of_one_le_left (norm_nonneg _) hd).trans hu

end Q484.Criterion

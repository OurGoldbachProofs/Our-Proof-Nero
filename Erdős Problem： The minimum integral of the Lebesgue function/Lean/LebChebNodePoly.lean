import LebBase
open Real Polynomial Polynomial.Chebyshev
noncomputable section
namespace Leb
variable {n : ℕ}

theorem cheb_cos_angle (j : Fin n) : Real.cos ((n:ℝ)*angle n j)=0 := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos j))
  rw [Real.cos_eq_zero_iff]
  use (j.val : ℤ)
  unfold angle
  push_cast
  field_simp

theorem cheb_prod_cos (hn : 0 < n) (t : ℝ) :
    (2 : ℝ)^(n-1) * ∏ j : Fin n, (Real.cos t - zeros n j) = Real.cos (n*t) := by
  have inj := (Finset.range n).nodup_map_iff_injOn.mp (roots_T_real_nodup n)
  have split : (T ℝ n).Splits := by
    rw [splits_iff_card_roots,roots_T_real,Finset.card_val,Finset.card_image_of_injOn inj]
    simp
  have eq := split.eval_eq_prod_roots (Real.cos t)
  rw [T_real_cos,leadingCoeff_T,roots_T_real] at eq
  simp only [Int.cast_natCast,Int.natAbs_natCast] at eq
  rw [eq]
  congr 1
  change _ = ∏ x ∈ (Finset.range n).image (fun k : ℕ => Real.cos ((2*k+1)*π/(2*n))), (Real.cos t - x)
  rw [Finset.prod_image inj, Finset.prod_range]
  apply Finset.prod_congr rfl
  intro i _
  unfold zeros angle
  congr 2
  field_simp

#print axioms cheb_prod_cos
end Leb

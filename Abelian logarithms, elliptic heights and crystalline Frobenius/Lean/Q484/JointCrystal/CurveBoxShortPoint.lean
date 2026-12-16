import Q484.JointCrystal.CurveBoxShort
import Q484.HeightGrid.HValueUnit

namespace Q484.JointCrystal.CurveBoxShort
open Q484.HeightGrid PowerSeries
noncomputable section
set_option maxHeartbeats 2500000

variable {K V : Type} [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] [AddCommGroup V]

omit [CharZero K] [IsUltrametricDist K] [CompleteSpace K] in
private theorem shortMonomial (x t : K) (k : ℕ) :
    hValue (C x * X^k) t = x * t^k := by
  unfold hValue
  rw [tsum_eq_single k]
  · simp [coeff_C_mul, coeff_X_pow]
  · intro n hn
    simp [coeff_C_mul, coeff_X_pow, hn, Ne.symm hn]

theorem shortPoint (D : CurveBoxShort K V) {t : K} (ht₀ : t ≠ 0) (ht : D.B*‖t‖ < 1) :
    hValue (hQInv D.X₀) t ≠ 0 ∧ hValue (hRInv D.Y₀) t ≠ 0 ∧
    ∀ u, u ≠ 0 → (hValue (hQInv D.X₀) t)⁻¹ ≠ D.x u := by
  have hb := zero_le_one.trans D.hB
  have summ (P : PowerSeries K) (h : ∀ n, ‖coeff n P‖ ≤ D.B^n) :
      Summable (fun n : ℕ => ‖P.coeff n * t^n‖) :=
    hValue_summable (A := 1) (fun n => by simpa using h n) hb ht
  obtain ⟨_,hq,hr⟩ := hParameter_bound D.hx D.hy D.hB D.h₂ D.hX D.hY
  obtain ⟨_,eq,er⟩ := hParameter_identities D.hx D.hy
  have q := hValue_mul (summ _ hq) (summ _ D.hX)
  have r := hValue_mul (summ _ hr) (summ _ D.hY)
  rw [eq,show hValue (X^2) t = t^2 by simpa using shortMonomial (1 : K) t 2] at q
  rw [er,shortMonomial] at r
  have nq := left_ne_zero_of_mul (q.symm.trans_ne (pow_ne_zero 2 ht₀))
  have nr := left_ne_zero_of_mul (r.symm.trans_ne
    (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (by norm_num))) (pow_ne_zero 3 ht₀)))
  refine ⟨nq,nr,?_⟩
  intro u hu he
  let P : PowerSeries K := C (D.x u) * X^2
  have hp (n : ℕ) : ‖coeff n P‖ ≤ D.B^n := by
    by_cases hn : n = 2
    · subst n
      simpa [P,coeff_C_mul,coeff_X_pow] using
        (D.bound u hu).1.trans (le_self_pow₀ D.hB (show (2 : ℕ) ≠ 0 by decide))
    simpa [P,coeff_C_mul,coeff_X_pow,hn,Ne.symm hn] using pow_nonneg hb n
  have hc : constantCoeff (D.X₀ - P) = 1 := by simp [P,D.hx]
  have hs (n : ℕ) : ‖coeff n (D.X₀ - P)‖ ≤ D.B^n := by
    rw [map_sub,sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (D.hX n) (by rw [norm_neg]; exact hp n))
  have hn := (hValue_unit hc (fun n => ⟨hs n,hSeries_inv_bound hc hs hb n⟩) hb ht).1
  have ev : hValue (D.X₀ - P) t = hValue D.X₀ t - hValue P t := by
    simp only [hValue,map_sub,sub_mul,(summ _ D.hX).of_norm.tsum_sub (summ _ hp).of_norm]
  apply hn
  rw [ev,show hValue P t = D.x u * t^2 from shortMonomial _ _ _,← he,q,
    ← mul_assoc, inv_mul_cancel₀ nq, one_mul, sub_self]

end
end Q484.JointCrystal.CurveBoxShort

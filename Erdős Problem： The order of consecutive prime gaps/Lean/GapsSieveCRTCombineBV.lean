import GapsSieveCRTCombine
import GapsSieveCRTBVBound
open Finset Filter
namespace Gaps.Sieve

theorem crt_move_bv {N W X : ℕ} (hn : (1:ℝ) ≤ N) (hw : 0 < W)
    (uw : (W:ℝ) ≤ (N:ℝ)^(0.1:ℝ)) (ux : (X:ℝ) ≤ (N:ℝ)^(0.1:ℝ))
    {q : ℕ} (hq : q ∈ Icc 1 X) :
    W*q ∈ Icc 1 ⌊(N:ℝ)^(1/3:ℝ)⌋₊ := by
  have hp : (0:ℝ) < N := lt_of_lt_of_le zero_lt_one hn
  obtain ⟨lo,hi⟩ := mem_Icc.mp hq
  refine mem_Icc.mpr ⟨Nat.mul_pos hw lo,Nat.le_floor ?_⟩
  rw [Nat.cast_mul]
  refine (mul_le_mul uw ((Nat.cast_le.mpr hi).trans ux) (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

theorem crt_log_absorb (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, (h:ℝ) ≤ Real.log N →
    (N:ℝ)/(Real.log N)^(A+1) + (N:ℝ)^(0.96:ℝ) * (2*h) ≤ (N:ℝ)/(Real.log N)^A := by
  have t : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,t.eventually (eventually_ge_atTop 2),
    crt_log_pow (A+3) (δ := 0.04) (by norm_num)] with N hn hl hb h hh
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have p : 0 < Real.log N := by linarith
  have hsmall : 4*(h:ℝ)*Real.log N^A ≤ (N:ℝ)^(0.04:ℝ) := by
    calc
      _ ≤ Real.log N^2 * Real.log N * Real.log N^A := by
        have : (4:ℝ) ≤ Real.log N ^ 2 := by nlinarith
        gcongr
      _ = Real.log N^(A+3) := by rw [pow_add]; ring
      _ ≤ _ := (pow_le_pow_left₀ p.le (by linarith : Real.log N ≤ 1+Real.log N) _).trans hb
  have hb' := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (N:ℝ)^(0.96:ℝ))
  rw [← Real.rpow_add hp,show (0.96:ℝ)+0.04=1 by norm_num,Real.rpow_one] at hb'
  have half : (N:ℝ)^(0.96:ℝ)*(2*h) ≤ (N:ℝ)/(Real.log N^A*2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have other : (N:ℝ)/(Real.log N)^(A+1) ≤ (N:ℝ)/(Real.log N^A*2) := by
    rw [pow_succ]
    gcongr
  exact (add_le_add other half).trans_eq (by field_simp; ring)

theorem weighted_error_of_bv (K A : ℕ)
    (bv : ∀ B : ℕ, ∀ᶠ N : ℕ in atTop,
      ∑ q ∈ Icc 1 ⌊(N:ℝ) ^ (1/3:ℝ)⌋₊, crtError N q ≤ (N:ℝ)/(Real.log N)^B) :
    ∀ᶠ N : ℕ in atTop, ∀ W h : ℕ, 0 < W → (W:ℝ) ≤ (N:ℝ)^(0.1:ℝ) →
    (h:ℝ) ≤ Real.log N → ∀ D : Finset ((Fin K→ℕ) × (Fin K→ℕ)),
    (∀ z ∈ D, tupleFree z) → (∀ z ∈ D, (modulus z:ℝ) ≤ (N:ℝ)^(0.1:ℝ)) →
    ∑ z ∈ D, (2:ℝ)^(modulus z).primeFactors.card *
      (crtError N (W*modulus z) + 2*h) ≤ (N:ℝ)/(Real.log N)^A := by
  let C := 2^(2*K+1)
  filter_upwards [eventually_ge_atTop 1,weighted_bv (A+1) C,
    bv (2*(A+1)+C^2+3), unweighted_error K, crt_log_absorb A]
    with N hn ht hb hu hl W h hw uw hh D hf hm
  let X := ⌊(N:ℝ)^(0.1:ℝ)⌋₊
  have b : (1:ℝ) ≤ N := by exact_mod_cast hn
  have ux : (X:ℝ) ≤ (N:ℝ)^(0.1:ℝ) := Nat.floor_le (by positivity)
  have x : X ≤ N := Nat.cast_le (α := ℝ) |>.mp
    (ux.trans ((Real.rpow_le_rpow_of_exponent_le b (by norm_num : (0.1:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)))
  have m := modulus_weighted D hf X (fun z hz => Nat.le_floor (hm z hz))
    (fun q => crtError N (W*q)) (fun q hq => bv_raw_nonneg (Nat.mul_pos hw (mem_Icc.mp hq).1))
  have main : ∑ z ∈ D, (2:ℝ)^(modulus z).primeFactors.card *
      crtError N (W*modulus z) ≤ (N:ℝ)/(Real.log N)^(A+1) := by
    refine m.trans (ht X x _ (fun q hq => bv_raw_nonneg (Nat.mul_pos hw (mem_Icc.mp hq).1)) ?_ ?_)
    · intro q hq
      obtain ⟨lo,hi⟩ := mem_Icc.mp (crt_move_bv b hw uw ux hq)
      have bound : W*q ≤ N := by
        have how := Nat.floor_mono ((Real.rpow_le_rpow_of_exponent_le b
          (by norm_num : (1/3:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
        rw [Nat.floor_natCast] at how
        exact hi.trans how
      have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q from (mem_Icc.mp hq).1)
      exact (bv_raw_bound lo bound).trans (div_le_div_of_nonneg_left (by positivity) qp
        (by exact_mod_cast Nat.le_mul_of_pos_left q hw))
    · refine le_trans ?_ hb
      refine sum_le_sum_of_injOn (fun q => W*q) (fun _ _ _ _ he => Nat.mul_left_cancel hw he) ?_ ?_ ?_
      · intro y hy
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
        exact crt_move_bv b hw uw ux hq
      · intro q hq
        exact le_rfl
      · intro y hy _
        exact bv_raw_nonneg (mem_Icc.mp hy).1
  simp only [mul_add, sum_add_distrib, ← sum_mul]
  refine (add_le_add main (mul_le_mul_of_nonneg_right
    (hu D hf (fun z hz => (hm z hz).trans (Real.rpow_le_rpow_of_exponent_le b (by norm_num))))
    (by positivity : 0 ≤ (2:ℝ)*h))).trans (hl h hh)

#print axioms weighted_error_of_bv
end Gaps.Sieve


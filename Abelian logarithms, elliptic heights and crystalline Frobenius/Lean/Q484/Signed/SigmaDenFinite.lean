import Q484.Signed.SigmaPointDisc

namespace Q484.Signed
open PowerSeries WeierstrassCurve.Affine

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {W : WeierstrassCurve.Affine K}

private theorem sigma_den_zero {x y : K} (h : W.Nonsingular x y)
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
    (a b : PowerSeries K) (ha : constantCoeff a = x) (hb : constantCoeff b = y)
    (dx : derivative a = 2*b) (dy : derivative b = 3*a^2 + 2*C W.a₂*a + C W.a₄) :
    ∃ u : PowerSeries K, constantCoeff u ≠ 0 ∧
      a - C x = X ^ (if y = 0 then 2 else 1 : ℕ) * u := by
  obtain ⟨r,hr⟩ := X_dvd_iff.mpr (show constantCoeff (a - C x) = 0 by simp [ha])
  have de := congrArg (fun z : PowerSeries K => derivative z) hr
  simp only [map_sub, derivative_C, sub_zero, dx, Derivation.leibniz, derivative_X,
    smul_eq_mul, mul_one, one_mul] at de
  have cr : constantCoeff r = 2*y := by
    simpa [hb,map_ofNat] using (congrArg constantCoeff de).symm
  by_cases hy : y = 0
  · obtain ⟨s,hs⟩ := X_dvd_iff.mpr (show constantCoeff r = 0 by rw [cr,hy,mul_zero])
    refine ⟨s,?_,by rw [if_pos hy,hr,hs,pow_two,mul_assoc]⟩
    have hd := congrArg (fun z : PowerSeries K => derivative z) de
    rw [hs] at hd
    simp only [Derivation.leibniz, map_add, derivative_X, smul_eq_mul, dy] at hd
    have he := congrArg constantCoeff hd
    simp [ha,hb,hy,map_ofNat] at he
    intro hz
    rw [hz] at he
    have hn := ((nonsingular_iff' ..).mp h).2
    simp [h1,h3,hy] at hn
    apply hn
    linear_combination -he / 2
  · exact ⟨r,by rw [cr]; exact mul_ne_zero (by norm_num) hy,by rw [if_neg hy,pow_one,hr]⟩

set_option maxHeartbeats 900000 in
theorem sigma_den_finite (G : AddSubgroup W.Point) [Fintype G] [DecidablePred (· ∈ G)]
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) {x y : K} (h : W.Nonsingular x y)
    (a b : PowerSeries K) (ha : constantCoeff a = x) (hb : constantCoeff b = y)
    (dx : derivative a = 2*b) (dy : derivative b = 3*a^2 + 2*C W.a₂*a + C W.a₄)
    (l : K) (hl : l ≠ 0) :
    ∃ u : PowerSeries K, constantCoeff u ≠ 0 ∧
      C (l^2) * ∏ T ∈ (Finset.univ : Finset G).erase 0,
        (a - C (sigmaPointX (T : W.Point))) =
      X ^ (2 * (if Point.some x y h ∈ G then 1 else 0) : ℕ) * u := by
  classical
  let P := Point.some x y h
  let m (T : G) := (if P = (T : W.Point) then 1 else 0 : ℕ) +
    (if P = -(T : W.Point) then 1 else 0)
  have np : P ≠ 0 := by unfold P; intro e; cases e
  have neg : P = -P ↔ y = 0 := by
    unfold P
    rw [Point.neg_some,Point.some.injEq]
    simp [negY,h1,h3]
    constructor
    · intro e
      linear_combination e / 2
    · intro e
      simp [e]
  have hf (T : G) (ht : T ∈ (Finset.univ : Finset G).erase 0) :
      ∃ r : PowerSeries K, constantCoeff r ≠ 0 ∧
        a - C (sigmaPointX (T : W.Point)) = X ^ m T * r := by
    have nz : (T : W.Point) ≠ 0 := fun e => (Finset.mem_erase.mp ht).1 (Subtype.ext e)
    have eq : x = sigmaPointX (T : W.Point) ↔ P = T.val ∨ P = -T.val := by
      change x = sigmaPointX (T : W.Point) ↔ P = (T : W.Point) ∨ P = -(T : W.Point)
      generalize (T : W.Point) = Q at nz ⊢
      cases Q with
      | zero => exact (nz rfl).elim
      | some i j k => exact Point.X_eq_iff
    by_cases hx : x = sigmaPointX (T : W.Point)
    · have em : m T = (if y = 0 then 2 else 1 : ℕ) := by
        unfold m
        rcases eq.mp hx with t | t
        · rw [← t,if_pos rfl]
          by_cases hy : y = 0 <;> simp [neg,hy]
        · have t' : (T : W.Point) = -P := by rw [t,neg_neg]
          rw [t',neg_neg,if_pos rfl]
          by_cases hy : y = 0 <;> simp [neg,hy]
      rw [← hx,em]
      exact sigma_den_zero h h1 h3 a b ha hb dx dy
    · have hn := not_or.mp (mt eq.mpr hx)
      exact ⟨a - C (sigmaPointX (T : W.Point)),by simpa [ha] using sub_ne_zero.mpr hx,
        by simp [m,hn.1,hn.2]⟩
  have sum : (∑ T ∈ (Finset.univ : Finset G).erase 0, m T) =
      2 * (if P ∈ G then 1 else 0 : ℕ) := by
    have hd := sigma_divisor_coeff G P
    simp only [ite_eq_right np, mul_zero, sub_zero] at hd
    unfold m
    exact_mod_cast hd
  choose! r hr he using hf
  refine ⟨C (l^2) * ∏ T ∈ (Finset.univ : Finset G).erase 0, r T,?_,?_⟩
  · rw [map_mul,map_prod,constantCoeff_C]
    exact mul_ne_zero (pow_ne_zero _ hl) (Finset.prod_ne_zero_iff.mpr hr)
  · rw [Finset.prod_congr rfl he,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,sum]
    ring

end Q484.Signed

import Mathlib

namespace Q484.General
open MvPolynomial

variable {θ κ : Type} [Fintype κ] [DecidableEq κ]

private theorem clear_polynomial (p : MvPolynomial θ ℚ) :
    ∃ (d : ℕ) (q : MvPolynomial θ ℤ), 0 < d ∧
      MvPolynomial.map (Int.castRingHom ℚ) q = d • p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c.den, C c.num, c.den_pos, ?_⟩
    rw [map_C]
    change C (σ := θ) (c.num : ℚ) = c.den • C c
    rw [← Rat.den_mul_eq_num, map_mul,
      map_natCast, nsmul_eq_mul]
  | add p q hp hq =>
    obtain ⟨d, a, hd, ha⟩ := hp
    obtain ⟨e, b, he, hb⟩ := hq
    refine ⟨d * e, e • a + d • b, Nat.mul_pos hd he, ?_⟩
    rw [map_add, map_nsmul, map_nsmul, ha, hb, ← mul_smul, ← mul_smul,
      Nat.mul_comm e d, smul_add]
  | mul_X p i hp =>
    obtain ⟨d, a, hd, ha⟩ := hp
    refine ⟨d, a * X i, hd, ?_⟩
    rw [map_mul, map_X, ha, smul_mul_assoc]

theorem clear_matrix (T : Matrix κ κ (MvPolynomial θ ℚ)) :
    ∃ (d : ℕ) (L : Matrix κ κ (MvPolynomial θ ℤ)), 0 < d ∧
      ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (L i j) = d • T i j := by
  choose d a hd ha using fun i j => clear_polynomial (T i j)
  let D := ∏ i, ∏ j, d i j
  have hp : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hd i j
  have hdiv (i j : κ) : d i j ∣ D :=
    dvd_trans (Finset.dvd_prod_of_mem (d i) (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem (fun k => ∏ l, d k l) (Finset.mem_univ i))
  choose m hm using fun i j => (show ∃ n, D = d i j * n from hdiv i j)
  refine ⟨D, Matrix.of fun i j => m i j • a i j, hp, ?_⟩
  intro i j
  rw [Matrix.of_apply, map_nsmul, ha, ← mul_smul, Nat.mul_comm, ← hm]

variable {T : Matrix κ κ (MvPolynomial θ ℚ)} {d : ℕ}
  {L : Matrix κ κ (MvPolynomial θ ℤ)}

private theorem eval_cast (x : θ → ℂ) (p : MvPolynomial θ ℤ) :
    eval₂Hom (Int.castRingHom ℂ) x p =
      eval₂Hom (Rat.castHom ℂ) x (MvPolynomial.map (Int.castRingHom ℚ) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, map_X]
    simp

theorem cleared_eval
    (h : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (L i j) = d • T i j)
    (x : θ → ℂ) :
    L.map (eval₂Hom (Int.castRingHom ℂ) x) =
      (d : ℂ) • T.map (eval₂Hom (Rat.castHom ℂ) x) := by
  ext i j
  rw [Matrix.map_apply, eval_cast, h, map_nsmul, nsmul_eq_mul,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

theorem cleared_det_ne_zero
    (h : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (L i j) = d • T i j)
    (hd : 0 < d) (ht : T.det ≠ 0) : L.det ≠ 0 := by
  let f := MvPolynomial.map (Int.castRingHom ℚ) (σ := θ)
  have he : L.map f = (d : MvPolynomial θ ℚ) • T := by
    ext i j : 1
    exact (h i j).trans (nsmul_eq_mul d (T i j))
  intro hz
  have hz' := congrArg f hz
  rw [RingHom.map_det, map_zero] at hz'
  change (L.map f).det = 0 at hz'
  rw [he, Matrix.det_smul] at hz'
  exact (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')) ht) hz'

theorem cleared_value
    (h : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (L i j) = d • T i j)
    (hd : 0 < d) (x : θ → ℂ) {v y : κ → ℂ}
    (hy : y = (T.map (eval₂Hom (Rat.castHom ℂ) x)).mulVec v) :
    y = (L.map (eval₂Hom (Int.castRingHom ℂ) x)).mulVec ((d : ℂ)⁻¹ • v) := by
  have hne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [cleared_eval h x, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
    mul_inv_cancel₀ hne, one_smul, hy]

theorem cleared_coordinate (hd : 0 < d) {v : κ → ℂ} {i : κ} (hi : v i ≠ 0) :
    ((d : ℂ)⁻¹ • v) i ≠ 0 := by
  exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hd.ne')) hi

end Q484.General

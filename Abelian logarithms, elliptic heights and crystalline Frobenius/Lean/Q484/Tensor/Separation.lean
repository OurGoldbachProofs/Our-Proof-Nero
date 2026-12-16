import Mathlib

namespace Q484.Tensor

open scoped BigOperators

private lemma sep_int_abs (a : ℤ) (ha : a ≠ 0) : 1 ≤ |(a : ℝ)| := by
  have h : 1 ≤ |a| := by rw [abs_eq_max_neg]; omega
  exact_mod_cast h

/-- Appendix A, separation of two Fourier values after extracting their integral
coefficients and the nonnegative common factor N/m. -/
theorem separation_lower_bound (r : ℝ) (hr : 0 ≤ r) (b : ℂ)
    (P Q : ℤ) (hne : P ≠ 0 ∨ Q ≠ 0) :
    r * ‖b‖ * min 1 |b.im| ≤ ‖(r : ℂ) * b * ((P : ℂ) * b + Q)‖ := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hr (norm_nonneg _))
  by_cases h : P = 0
  · have hQ : Q ≠ 0 := hne.resolve_left (not_not.mpr h)
    have h1 := Complex.abs_re_le_norm (Q : ℂ)
    simp only [Complex.intCast_re] at h1
    rw [h, Int.cast_zero, zero_mul, zero_add]
    exact (min_le_left _ _).trans ((sep_int_abs Q hQ).trans h1)
  · have h1 := Complex.abs_im_le_norm ((P : ℂ) * b + Q)
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im,
      Complex.intCast_re, zero_mul, add_zero, abs_mul] at h1
    exact (min_le_right _ _).trans
      ((le_mul_of_one_le_left (abs_nonneg _) (sep_int_abs P h)).trans h1)

/-- The ordered coordinates are x, v, S. -/
def sepZ (τ z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => ![τ, -z, (1 : ℂ)] i * ![τ, -z, (1 : ℂ)] j

theorem separation_sample_kernel (τ z H : ℂ) (h : 1 + H ≠ 0) :
    let t := sepZ τ z - ((z^2 + H*z)/(1+H)) • sepZ τ 1
    t.transpose = t ∧ t 1 1 = H * t 1 2 := by
  dsimp only
  constructor
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
      sepZ, Matrix.of_apply, smul_eq_mul]
    ring
  · simp [sepZ]
    field_simp
    <;> ring

/-- Integral parametrization gives all five independent coordinates with
an integral inverse, so no denominator is required for saturation. -/
def sepBasis (H : ℤ) (u : Fin 5 → ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![u 0, u 1, u 2; u 1, H * u 4, u 4; u 2, u 4, u 3]

theorem separation_basis (H : ℤ) (t : Matrix (Fin 3) (Fin 3) ℤ)
    (hs : t.transpose = t) (hv : t 1 1 = H * t 1 2) :
    ∃! u, sepBasis H u = t := by
  have symm (i j : Fin 3) : t j i = t i j :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M i j) hs
  refine ⟨![t 0 0, t 0 1, t 0 2, t 2 2, t 1 2], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact hv.symm | exact symm _ _
  · intro u hu
    rw [← hu]
    funext i
    fin_cases i <;> rfl

/-- A skew lift uses the two frequencies a and aᵀ, which are both in the
cube. Equality of labels is the annihilator condition for their difference. -/
theorem separation_skew_collision {ι L : Type*} [Fintype ι]
    (N : ℕ) (label : Matrix ι ι ℕ → L) (h : Matrix ι ι ℂ)
    (hs : h.transpose = h)
    (conditioned : ∀ a b : Matrix ι ι ℕ, (∀ i j, a i j < N) →
      (∀ i j, b i j < N) → label a = label b →
      (∑ i, ∑ j, (a i j : ℂ) * h i j) =
      (∑ i, ∑ j, (b i j : ℂ) * h i j) → a = b)
    (a : Matrix ι ι ℕ) (ha : ∀ i j, a i j < N)
    (hl : label a = label a.transpose) : a = a.transpose := by
  apply conditioned a a.transpose ha (fun i j => ha j i) hl
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have e : h i j = h j i := congrArg (fun M : Matrix ι ι ℂ => M j i) hs
  rw [Matrix.transpose_apply, e]

/-- The positive part of a bounded integral skew lift lies in the frequency
cube and recovers the lift by subtraction of its transpose. -/
theorem separation_skew_lift {ι : Type*} (N : ℕ)
    (c : Matrix ι ι ℤ) (hs : ∀ i j, c i j = -c j i)
    (hc : ∀ i j, |c i j| < (N : ℤ)) :
    ∃ a : Matrix ι ι ℕ, (∀ i j, a i j < N) ∧
      ∀ i j, (a i j : ℤ) - a j i = c i j := by
  refine ⟨Matrix.of fun i j => (c i j).toNat, ?_, ?_⟩
  · intro i j
    rw [Matrix.of_apply]
    have h := abs_lt.mp (hc i j)
    omega
  · intro i j
    simp only [Matrix.of_apply]
    have h := hs i j
    omega

theorem separation_transport {G : Type*} [AddCommGroup G]
    (S W : AddSubgroup G) (g : G ≃+ G) (hg : W.map g.toAddMonoidHom = W)
    (h : S ⊔ W = ⊤) : S.map g.toAddMonoidHom ⊔ W = ⊤ := by
  rw [← hg, ← AddSubgroup.map_sup, h]
  apply top_unique
  intro x _
  exact ⟨g.symm x, AddSubgroup.mem_top _, g.apply_symm_apply x⟩

end Q484.Tensor

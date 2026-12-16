import Q484.Spectral.ShiftedLaurent

namespace Q484.Spectral

open Polynomial

/-- Both signs embed Gaussian integers in ℂ. The indeterminate is fixed. -/
noncomputable def gaussianEmbedding (z : ℂ) (hz : z^2 = -1) : GaussianInt →+* ℂ where
  toFun a := (a.re : ℂ) + a.im * z
  map_zero' := by change ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * z = 0; simp
  map_one' := by change ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * z = 1; simp
  map_add' a b := by
    change ((a.re + b.re : ℤ) : ℂ) + ((a.im + b.im : ℤ) : ℂ) * z = _
    push_cast
    ring
  map_mul' a b := by
    change ((a.re*b.re + (-1)*a.im*b.im : ℤ) : ℂ) +
      ((a.re*b.im + a.im*b.re : ℤ) : ℂ) * z = _
    push_cast
    linear_combination -(a.im : ℂ) * (b.im : ℂ) * hz

noncomputable def gaussianPlus := gaussianEmbedding Complex.I Complex.I_sq
noncomputable def gaussianMinus := gaussianEmbedding (-Complex.I) (by rw [neg_sq, Complex.I_sq])

theorem gaussianPair (a : GaussianInt) :
    gaussianPlus a + gaussianMinus a = 2 * (a.re : ℂ) := by
  change ((a.re : ℂ) + a.im * Complex.I) + ((a.re : ℂ) + a.im * (-Complex.I)) = _
  ring

def gaussianSupport (d : ℕ) (p : Polynomial GaussianInt) : Finset ℤ :=
  p.support.image fun i : ℕ => (i : ℤ) - d

def gaussianRealCoeff (d : ℕ) (p : Polynomial GaussianInt) (i : ℤ) : ℤ :=
  (p.coeff (i+d).toNat).re

noncomputable def gaussianEval (f : GaussianInt →+* ℂ) (d : ℕ) (x : ℂ)
    (p : Polynomial GaussianInt) : ℂ := x ^ (-(d : ℤ)) * eval₂RingHom f x p

theorem gaussianSupport_bounds {d : ℕ} {p : Polynomial GaussianInt}
    (h : p.natDegree ≤ 2*d) :
    ∀ i ∈ gaussianSupport d p, -(d : ℤ) ≤ i ∧ i ≤ d := by
  intro i hi
  unfold gaussianSupport at hi
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  have := le_natDegree_of_ne_zero (mem_support_iff.mp hk)
  omega

theorem gaussianEval_expansion (f : GaussianInt →+* ℂ) (d : ℕ) (x : ℂ)
    (hx : x ≠ 0) (p : Polynomial GaussianInt) :
    gaussianEval f d x p = ∑ i ∈ gaussianSupport d p,
      f (p.coeff (i+d).toNat) * x ^ i := by
  unfold gaussianSupport gaussianEval
  rw [Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_add_cancel, Int.toNat_natCast, map_mul, map_pow]
  have hC : eval₂RingHom f x (C (p.coeff i)) = f (p.coeff i) := eval₂_C _ _
  have hX : eval₂RingHom f x X = x := eval₂_X _ _
  simp only [hC, hX, sub_eq_add_neg, zpow_add₀ hx, zpow_natCast]
  ring

theorem gaussianRealEval (d : ℕ) (x : ℂ) (hx : x ≠ 0) (p : Polynomial GaussianInt) :
    (∑ i ∈ gaussianSupport d p, (gaussianRealCoeff d p i : ℂ) * x ^ i) =
      (gaussianEval gaussianPlus d x p + gaussianEval gaussianMinus d x p) / 2 := by
  rw [gaussianEval_expansion _ _ _ hx, gaussianEval_expansion _ _ _ hx,
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_mul, gaussianPair, gaussianRealCoeff]
  ring

theorem gaussianInterpolate (d m : ℕ) (x : Fin (2*d+1) → ℂ)
    (hx : Function.Injective x) (hn : ∀ j, x j ≠ 0) :
    ∃ w : Fin (2*d+1) → ℂ, ∀ p : Polynomial GaussianInt, p.natDegree ≤ 2*d →
      (dyadicTrunc (gaussianSupport d p) (gaussianRealCoeff d p) m : ℂ) =
      ∑ j, w j * (gaussianEval gaussianPlus d (x j) p +
        gaussianEval gaussianMinus d (x j) p) / 2 := by
  obtain ⟨w, hw⟩ := dyadicTrunc_interpolate d m x hx hn
  refine ⟨w, fun p hp => ?_⟩
  rw [hw _ _ (gaussianSupport_bounds hp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gaussianRealEval _ _ (hn j), mul_div_assoc]

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem gaussianMatrix_mul (f : GaussianInt →+* ℂ) (d e : ℕ) (x : ℂ) (hx : x ≠ 0)
    (M : Matrix α ι GaussianInt[X]) (N : Matrix ι β GaussianInt[X]) :
    (M * N).map (gaussianEval f (d+e) x) =
      M.map (gaussianEval f d x) * N.map (gaussianEval f e x) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, gaussianEval, map_sum, map_mul,
    Finset.mul_sum, Nat.cast_add, neg_add, zpow_add₀ hx]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem gaussianMatrix_chain (f : GaussianInt →+* ℂ) (d : ℕ) (x : ℂ) (hx : x ≠ 0)
    (M : ℕ → Matrix ι ι GaussianInt[X]) (s : ℕ) :
    (polynomialChain M s).map (gaussianEval f (s*d) x) =
      gaugeProduct (fun j => (M j).map (gaussianEval f d x)) s := by
  induction s with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [polynomialChain, gaugeProduct, Matrix.one_apply, h, gaussianEval]
  | succ s ih =>
    rw [polynomialChain, Nat.succ_mul, Nat.add_comm, gaussianMatrix_mul f _ _ _ hx, ih,
      gaugeProduct]

theorem gaussianTensor_eval (f : GaussianInt →+* ℂ) (x : ℂ) (hx : x ≠ 0)
    (d l b s n : ℕ) (M : ℕ → Matrix ι ι GaussianInt[X])
    (L : Matrix α ι GaussianInt[X]) (R : Matrix ι β GaussianInt[X])
    (u : Fin n → α) (v : Fin n → β) :
    gaussianEval f (n*(l+s*d+b)) x (∏ k, (L * polynomialChain M s * R) (u k) (v k)) =
      ∏ k, (L.map (gaussianEval f l x) *
        gaugeProduct (fun i => (M i).map (gaussianEval f d x)) s *
        R.map (gaussianEval f b x)) (u k) (v k) := by
  rw [← gaussianMatrix_chain f d x hx, ← gaussianMatrix_mul f l _ x hx,
    ← gaussianMatrix_mul f _ b x hx]
  simp only [Matrix.map_apply, gaussianEval, map_prod, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_mul, mul_comm (n : ℤ), ← neg_mul, _root_.zpow_mul, zpow_natCast]

theorem gaussianTensor_support (d l b s n : ℕ) (M : ℕ → Matrix ι ι GaussianInt[X])
    (L : Matrix α ι GaussianInt[X]) (R : Matrix ι β GaussianInt[X])
    (hM : ∀ j < s, entryDegreeLE (M j) (2*d))
    (hL : entryDegreeLE L (2*l)) (hR : entryDegreeLE R (2*b))
    (u : Fin n → α) (v : Fin n → β) :
    (∏ k, (L * polynomialChain M s * R) (u k) (v k)).natDegree ≤ 2*(n*(l+s*d+b)) := by
  have hc := polynomialChain_degree M (fun _ => 2*d) s hM
  have h := entryDegree_mul (entryDegree_mul hL hc) hR
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  apply (tensorCopies_degree_eval h n u v).1.trans
  exact le_of_eq (by ring)

end Q484.Spectral

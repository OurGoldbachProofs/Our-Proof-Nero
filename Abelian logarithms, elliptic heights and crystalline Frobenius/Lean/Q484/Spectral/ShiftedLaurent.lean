import Q484.Spectral.LaurentChain
import Q484.Spectral.LaurentInterpolate

namespace Q484.Spectral

open Polynomial Matrix

noncomputable def shiftedEval (d : ℕ) (x : ℂ) (p : ℤ[X]) : ℂ :=
  x ^ (-(d : ℤ)) * (aeval x p)

def shiftedSupport (d : ℕ) (p : ℤ[X]) : Finset ℤ :=
  p.support.image fun i : ℕ => (i : ℤ) - d

def shiftedCoeff (d : ℕ) (p : ℤ[X]) (i : ℤ) : ℤ := p.coeff (i + d).toNat

theorem shiftedEval_sum (d : ℕ) (x : ℂ) (hx : x ≠ 0) (p : ℤ[X]) :
    (∑ i ∈ shiftedSupport d p, (shiftedCoeff d p i : ℂ) * x ^ i) = shiftedEval d x p := by
  unfold shiftedSupport shiftedEval
  rw [Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shiftedCoeff, sub_add_cancel, Int.toNat_natCast]
  simp only [map_mul, map_pow,
    aeval_C, aeval_X, algebraMap_int_eq, sub_eq_add_neg, zpow_add₀ hx, zpow_natCast]
  change (p.coeff i : ℂ) * (x ^ i * x ^ (-(d : ℤ))) =
    x ^ (-(d : ℤ)) * ((p.coeff i : ℂ) * x ^ i)
  ring

theorem shiftedSupport_bounds {d : ℕ} {p : ℤ[X]} (h : p.natDegree ≤ 2*d) :
    ∀ i ∈ shiftedSupport d p, -(d : ℤ) ≤ i ∧ i ≤ d := by
  intro i hi
  unfold shiftedSupport at hi
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  have := le_natDegree_of_ne_zero (mem_support_iff.mp hk)
  omega

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem shiftedEval_mul (d e : ℕ) (x : ℂ) (hx : x ≠ 0)
    (M : Matrix α ι ℤ[X]) (N : Matrix ι β ℤ[X]) :
    (M * N).map (shiftedEval (d+e) x) =
      M.map (shiftedEval d x) * N.map (shiftedEval e x) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, shiftedEval, map_sum, map_mul,
    Finset.mul_sum, Nat.cast_add, neg_add, zpow_add₀ hx]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem shiftedEval_chain (d : ℕ) (x : ℂ) (hx : x ≠ 0)
    (M : ℕ → Matrix ι ι ℤ[X]) (s : ℕ) :
    (polynomialChain M s).map (shiftedEval (s*d) x) =
      gaugeProduct (fun j => (M j).map (shiftedEval d x)) s := by
  induction s with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [polynomialChain, gaugeProduct, Matrix.one_apply, h, shiftedEval]
  | succ s ih =>
    rw [polynomialChain, Nat.succ_mul, Nat.add_comm, shiftedEval_mul _ _ _ hx, ih,
      gaugeProduct]

theorem shiftedChain_interpolate (d l b s n m : ℕ)
    (M : ℕ → Matrix ι ι ℤ[X]) (L : Matrix α ι ℤ[X]) (R : Matrix ι β ℤ[X])
    (hM : ∀ j < s, entryDegreeLE (M j) (2*d))
    (hL : entryDegreeLE L (2*l)) (hR : entryDegreeLE R (2*b))
    (x : Fin (2 * (n * (l + s*d + b)) + 1) → ℂ)
    (hx : Function.Injective x) (hn : ∀ j, x j ≠ 0) :
    let P := L * polynomialChain M s * R
    let D := n * (l + s*d + b)
    ∃ w : Fin (2 * D + 1) → ℂ, ∀ (u : Fin n → α) (v : Fin n → β),
      let p := ∏ k, P (u k) (v k)
      (dyadicTrunc (shiftedSupport D p) (shiftedCoeff D p) m : ℂ) =
        ∑ j, w j * ∏ k, (L.map (shiftedEval l (x j)) *
          gaugeProduct (fun i => (M i).map (shiftedEval d (x j))) s *
          R.map (shiftedEval b (x j))) (u k) (v k) := by
  intro P D
  obtain ⟨w, hw⟩ := dyadicTrunc_interpolate D m x hx hn
  refine ⟨w, ?_⟩
  intro u v p
  have hc := polynomialChain_degree M (fun _ => 2*d) s hM
  have hp : entryDegreeLE P (2 * (l + s*d + b)) := by
    have h := entryDegree_mul (entryDegree_mul hL hc) hR
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
    rw [show 2 * (l + s*d + b) = 2*l + s*(2*d) + 2*b by ring]
    exact h
  have hd : p.natDegree ≤ 2*D := by
    apply (tensorCopies_degree_eval hp n u v).1.trans
    unfold D
    exact le_of_eq (by ring)
  rw [hw _ _ (shiftedSupport_bounds hd)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shiftedEval_sum D _ (hn j)]
  have he : P.map (shiftedEval (l + s*d + b) (x j)) =
      L.map (shiftedEval l (x j)) *
        gaugeProduct (fun i => (M i).map (shiftedEval d (x j))) s *
        R.map (shiftedEval b (x j)) := by
    unfold P
    rw [shiftedEval_mul _ _ _ (hn j), shiftedEval_mul _ _ _ (hn j),
      shiftedEval_chain _ _ (hn j)]
  rw [← he]
  simp only [Matrix.map_apply, shiftedEval, p, D, map_prod, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_mul, mul_comm (n : ℤ), ← neg_mul, _root_.zpow_mul, zpow_natCast]

end Q484.Spectral

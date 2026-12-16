import Q484.Compression.Vand
import Q484.Compression.LagrangeBounds

noncomputable section
namespace Q484.Compression
open Polynomial
variable {m : ℕ} (z : Fin m → ℂ)

def cardinalPoly (i : Fin m) : ℂ[X] :=
  (∏ j ∈ Finset.univ.erase i, (X - C (z j))) *
    C (∏ j ∈ Finset.univ.erase i, (z i - z j))⁻¹

theorem cardinalPoly_degree (i : Fin m) : (cardinalPoly z i).natDegree < m := by
  have h (s : Finset (Fin m)) :
      (∏ j ∈ s, (X - C (z j))).natDegree ≤ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_sub_C]
      omega
  refine lt_of_le_of_lt natDegree_mul_le ?_
  rw [natDegree_C, add_zero]
  refine lt_of_le_of_lt (h _) ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  exact Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos

theorem cardinalPoly_eval (hz : Function.Injective z) (i j : Fin m) :
    (cardinalPoly z i).eval (z j) = if i = j then 1 else 0 := by
  unfold cardinalPoly
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  split
  · subst j
    apply mul_inv_cancel₀
    exact Finset.prod_ne_zero_iff.mpr fun k hk =>
      sub_ne_zero.mpr (hz.ne (Finset.mem_erase.mp hk).1.symm)
  · rename_i hij
    have hzero : (∏ k ∈ Finset.univ.erase i, (z j - z k)) = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
        (sub_self _)
    rw [hzero, zero_mul]

def lagrangeInverse : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i k => (cardinalPoly z i).coeff k.val * (k.val.factorial : ℂ)

theorem lagrangeInverse_mul (hz : Function.Injective z) :
    lagrangeInverse z * taylorVandermonde z = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← cardinalPoly_eval z hz i j]
  calc
    _ = ∑ k : Fin m, (cardinalPoly z i).coeff k.val * z j ^ k.val := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lagrangeInverse, Matrix.of_apply, taylorVandermonde_apply]
      have hk : (k.val.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (cardinalPoly z i).coeff k * z j ^ k)]
      exact (eval_eq_sum_range' (p := cardinalPoly z i) (n := m)
        (cardinalPoly_degree z i) (z j)).symm

theorem sharp_inverse_bound (R δ : ℝ) (hr : 1 ≤ R) (hs : ∀ j, ‖z j‖ ≤ R)
    (hd : 0 < δ) (hg : ∀ i j, i ≠ j → δ ≤ ‖z j - z i‖) (i k : Fin m) :
    ‖(taylorVandermonde z)⁻¹ i k‖ ≤
      ((R+1)^(m-1) * (δ^(m-1))⁻¹) * (m.factorial : ℝ) := by
  have hz : Function.Injective z := by
    intro a b hab
    by_contra ne
    have h := hg a b ne
    rw [hab, sub_self, norm_zero] at h
    exact hd.not_ge h
  have eq : lagrangeInverse z = (taylorVandermonde z)⁻¹ := by
    rw [← Matrix.one_mul (taylorVandermonde z)⁻¹, ← lagrangeInverse_mul z hz,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
        (taylorVandermonde_det_ne_zero hz)), Matrix.mul_one]
  have hb := normalized_lagrange_coeff_bound (Finset.univ.erase i) z R hr hs i δ hd
    (fun j hj => hg j i (Finset.mem_erase.mp hj).1) k.val
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hb
  rw [← eq, lagrangeInverse, Matrix.of_apply, norm_mul, Complex.norm_natCast]
  exact mul_le_mul hb (by exact_mod_cast Nat.factorial_le k.isLt.le) (by positivity)
    ((norm_nonneg _).trans hb)

end Q484.Compression

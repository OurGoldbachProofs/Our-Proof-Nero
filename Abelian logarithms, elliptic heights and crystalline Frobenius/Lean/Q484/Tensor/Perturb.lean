import Q484.Tensor.Boxes

namespace Q484.Tensor

open Finset

variable {ι P : Type*} [Fintype ι] [Fintype P] {n : ℕ}

private def exchangeGrid [DecidableEq ι] (i : ι) :
    ((ι → Fin n) × Fin n) ≃ ((ι → Fin n) × Fin n) where
  toFun x := (Function.update x.1 i x.2, x.1 i)
  invFun x := (Function.update x.1 i x.2, x.1 i)
  left_inv x := by simp
  right_inv x := by simp

/-- Rectangular compression. One real perturbation separates every
frequency difference. A spare coordinate gives all fibers the same type. -/
theorem perturb_integer_forms (v : P → ι → ℤ) (hv : ∀ p, ∃ i, v p i ≠ 0)
    (h : ι → ℝ) (hn : Fintype.card P < n) (ε : ℝ) (he : 0 ≤ ε) :
    ∃ z : ι → ℝ, (∀ i, |z i - h i| ≤ 2 * ε * n) ∧
      ∀ p, ε ≤ |∑ i, (v p i : ℝ) * z i| := by
  classical
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  let _ : NeZero n := ⟨hn0.ne'⟩
  choose k hk using hv
  let Z (x : ι → Fin n) (i : ι) := h i + 2 * ε * ((x i).val : ℝ)
  let bad (p : P) (x : (ι → Fin n) × Fin n) :=
    |∑ i, (v p i : ℝ) * Z x.1 i| < ε
  obtain ⟨x, hx⟩ := exists_good_grid (G := (ι → Fin n) × Fin n)
    (F := ι → Fin n) hn (by rw [Fintype.card_prod, Fintype.card_fin])
    (fun p => exchangeGrid (k p)) bad (by
      intro p x y bx by' hxy
      change Function.update x.1 (k p) x.2 = Function.update y.1 (k p) y.2 at hxy
      change x.1 (k p) = y.1 (k p)
      have rest : (∑ i ∈ univ.erase (k p), (v p i : ℝ) * Z x.1 i) =
          ∑ i ∈ univ.erase (k p), (v p i : ℝ) * Z y.1 i := by
        apply sum_congr rfl
        intro i hi
        have eq := congrFun hxy i
        simp only [Function.update_of_ne (mem_erase.mp hi).1] at eq
        simp only [Z, eq]
      unfold bad at bx by'
      rw [← add_sum_erase _ _ (mem_univ (k p))] at bx by'
      rw [← rest] at by'
      apply bad_fiber_unique (ε := ε) (a := (v p (k p) : ℝ) * (2 * ε))
        (c := (v p (k p) : ℝ) * h (k p) +
          ∑ i ∈ univ.erase (k p), (v p i : ℝ) * Z x.1 i)
      · have ha : 1 ≤ |v p (k p)| := by
          have := hk p
          rw [abs_eq_max_neg]
          omega
        have ha' : (1 : ℝ) ≤ |(v p (k p) : ℝ)| := by exact_mod_cast ha
        rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * ε by positivity)]
        exact le_mul_of_one_le_left (by positivity) ha'
      · convert bx using 2
        unfold Z
        ring
      · convert by' using 2
        unfold Z
        ring)
  refine ⟨Z x.1, ?_, fun p => le_of_not_gt (hx p)⟩
  intro i
  simp only [Z, add_sub_cancel_left]
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (x.1 i).isLt.le) (by positivity)

/-- The real parts separate all distinct frequencies. The imaginary
coordinates stay fixed and the norm bound is coordinatewise. -/
theorem perturb_frequencies (v : P → ι → ℤ) (hv : Function.Injective v)
    (h : ι → ℂ) (hn : Fintype.card P ^ 2 < n) (ε : ℝ) (he : 0 ≤ ε) :
    ∃ z : ι → ℂ, (∀ i, ‖z i - h i‖ ≤ 2 * ε * n) ∧
      ∀ p q, p ≠ q → ε ≤ ‖∑ i, ((v p i : ℂ) - (v q i : ℂ)) * z i‖ := by
  classical
  let pairs := {r : P × P // r.1 ≠ r.2}
  let d (r : pairs) (i : ι) := v r.val.1 i - v r.val.2 i
  have hd : ∀ r, ∃ i, d r i ≠ 0 := by
    intro r
    by_contra! eq
    exact r.property (hv (funext fun i => sub_eq_zero.mp (eq i)))
  have hcard : Fintype.card pairs < n := by
    have hle := Fintype.card_le_of_injective (fun r : pairs => r.val) Subtype.val_injective
    rw [Fintype.card_prod, ← sq] at hle
    exact hle.trans_lt hn
  obtain ⟨z, hz, hs⟩ := perturb_integer_forms d hd (fun i => (h i).re) hcard ε he
  let w (i : ι) := h i + ((z i - (h i).re : ℝ) : ℂ)
  refine ⟨w, ?_, ?_⟩
  · intro i
    simpa only [w, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz i
  intro p q hpq
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  simpa [Complex.re_sum, Complex.mul_re, w, d] using hs ⟨(p, q), hpq⟩

/-- Transport the coordinate error through the chosen lattice basis. -/
theorem perturb_basis_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : ι → E) (h z : ι → ℂ) (x : E) {R B : ℝ} (hR : 0 ≤ R)
    (hz : ∀ i, ‖z i - h i‖ ≤ R) (hb : ∀ i, ‖b i‖ ≤ B) :
    ‖(∑ i, z i • b i) - x‖ ≤ ‖(∑ i, h i • b i) - x‖ + Fintype.card ι * (R * B) := by
  rw [add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ i, h i • b i) _).trans
    (add_le_add ?_ le_rfl)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, R * B := by
      apply sum_le_sum
      intro i _
      rw [← sub_smul, norm_smul]
      exact mul_le_mul (hz i) (hb i) (norm_nonneg _) hR
    _ = _ := by simp

end Q484.Tensor

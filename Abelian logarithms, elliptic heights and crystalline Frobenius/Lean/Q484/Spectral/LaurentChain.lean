import Q484.Spectral.PackedGauge

namespace Q484.Spectral

open Polynomial Matrix

variable {K ι α β : Type*} [CommRing K]

def entryDegreeLE (M : Matrix α β K[X]) (d : ℕ) : Prop :=
  ∀ i j, (M i j).natDegree ≤ d

private theorem sumDegreeBound (s : Finset ι) (p : ι → K[X]) (d : ℕ)
    (h : ∀ i, (p i).natDegree ≤ d) : (∑ i ∈ s, p i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact natDegree_add_le _ _ |>.trans (max_le (h i) ih)

variable [Fintype ι]

theorem entryDegree_mul {M : Matrix α ι K[X]} {N : Matrix ι β K[X]} {d e : ℕ}
    (hM : entryDegreeLE M d) (hN : entryDegreeLE N e) : entryDegreeLE (M * N) (d + e) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sumDegreeBound _ _ _ fun k =>
    (natDegree_mul_le).trans (Nat.add_le_add (hM i k) (hN k j))

theorem polynomialMatrix_eval_mul (x : K) (M : Matrix α ι K[X]) (N : Matrix ι β K[X]) :
    (M * N).map (Polynomial.eval x) = M.map (Polynomial.eval x) * N.map (Polynomial.eval x) := by
  change (M * N).map (evalRingHom x) = M.map (evalRingHom x) * N.map (evalRingHom x)
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

variable [DecidableEq ι]

noncomputable def polynomialChain (M : ℕ → Matrix ι ι K[X]) : ℕ → Matrix ι ι K[X]
  | 0 => 1
  | j+1 => M j * polynomialChain M j

theorem polynomialChain_eval {K : Type*} [Field K] (M : ℕ → Matrix ι ι K[X]) (s : ℕ) (x : K) :
    (polynomialChain M s).map (Polynomial.eval x) =
      gaugeProduct (fun j => (M j).map (Polynomial.eval x)) s := by
  induction s with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [polynomialChain, gaugeProduct, Matrix.one_apply, h]
  | succ s ih => rw [polynomialChain, polynomialMatrix_eval_mul, ih, gaugeProduct]

theorem polynomialChain_degree (M : ℕ → Matrix ι ι K[X]) (d : ℕ → ℕ) (s : ℕ)
    (h : ∀ j < s, entryDegreeLE (M j) (d j)) :
    entryDegreeLE (polynomialChain M s) (∑ j ∈ Finset.range s, d j) := by
  induction s with
  | zero =>
    intro i j
    by_cases hij : i = j <;> simp [polynomialChain, Matrix.one_apply, hij]
  | succ s ih =>
    rw [polynomialChain, Finset.sum_range_succ, Nat.add_comm]
    exact entryDegree_mul (h s (by omega)) (ih fun j hj => h j (by omega))

theorem polynomialChain_endpoints {K : Type*} [Field K] (M : ℕ → Matrix ι ι K[X]) (d : ℕ → ℕ) (s : ℕ)
    (h : ∀ j < s, entryDegreeLE (M j) (d j)) (L : Matrix α ι K) (R : Matrix ι β K) :
    let P := L.map Polynomial.C * polynomialChain M s * R.map Polynomial.C
    entryDegreeLE P (∑ j ∈ Finset.range s, d j) ∧
    ∀ x : K, P.map (Polynomial.eval x) =
      L * gaugeProduct (fun j => (M j).map (Polynomial.eval x)) s * R := by
  dsimp only
  constructor
  · have hl : entryDegreeLE (L.map Polynomial.C) 0 := by intro i j; simp
    have hr : entryDegreeLE (R.map Polynomial.C) 0 := by intro i j; simp
    simpa only [zero_add, add_zero] using
      entryDegree_mul (entryDegree_mul hl (polynomialChain_degree M d s h)) hr
  · intro x
    rw [polynomialMatrix_eval_mul, polynomialMatrix_eval_mul, polynomialChain_eval]
    have hl : (L.map Polynomial.C).map (Polynomial.eval x) = L := by ext; simp
    have hr : (R.map Polynomial.C).map (Polynomial.eval x) = R := by ext; simp
    rw [hl, hr]

theorem tensorCopies_degree_eval {P : Matrix α β K[X]} {e : ℕ}
    (hp : entryDegreeLE P e) (n : ℕ) (u : Fin n → α) (v : Fin n → β) :
    (∏ k, P (u k) (v k)).natDegree ≤ n * e ∧
    ∀ x : K, (∏ k, P (u k) (v k)).eval x =
      ∏ k, (P.map (Polynomial.eval x)) (u k) (v k) := by
  constructor
  · suffices ∀ t : Finset (Fin n), (∏ k ∈ t, P (u k) (v k)).natDegree ≤ t.card * e by
      simpa using this Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
      exact natDegree_mul_le.trans (Nat.add_le_add (hp _ _) ih)
  · intro x
    exact map_prod (evalRingHom x) (fun k => P (u k) (v k)) Finset.univ

theorem entryPower_degree {P : Matrix α β K[X]} {e : ℕ}
    (hp : entryDegreeLE P e) (n : ℕ) (i : α) (j : β) :
    ((P i j)^n).natDegree ≤ n * e := by
  simpa using (tensorCopies_degree_eval hp n (fun _ => i) (fun _ => j)).1

omit [Fintype ι] [DecidableEq ι] in
theorem correctedBlock_degree {K : Type*} [Field K] {A : ℕ} (r s j : ℕ) (c : Fin A → Matrix ι ι K)
    (D : Matrix ((Fin r × Fin (packingBound A r s)) × ι)
      ((Fin r × Fin (packingBound A r s)) × ι) K) :
    entryDegreeLE (blockGauge r s j c + D.map Polynomial.C)
      ((packingBound A r s + r)^2) := by
  intro u v
  rw [Matrix.add_apply]
  apply (natDegree_add_le _ _).trans
  refine max_le ?_ (by simp)
  simp only [blockGauge, Matrix.of_apply, gaugeMatrix]
  split
  · unfold gaugePolynomial
    apply natDegree_mul_le.trans
    rw [natDegree_C, add_zero, natDegree_X_pow]
    have ha := u.1.1.isLt
    have hb := u.1.2.isLt
    have hc := v.1.2.isLt
    have h : |(u.1.2.val : ℤ) - v.1.2.val - u.1.1.val| ≤
        ((packingBound A r s + r : ℕ) : ℤ) := abs_le.mpr (by omega)
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, ← Int.natCast_pow] at hs
    omega
  · simp

end Q484.Spectral

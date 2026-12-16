import Q484.Quant.Support

namespace Q484.Upper
open NumberField MvPolynomial
open scoped Classical

variable {F V : Type} [Field F] [NumberField F] [Fintype V]

private theorem polyMulArch (l : InfinitePlace F) (p q : MvPolynomial V F)
    {B C : ℝ} {D : ℕ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hd : p.totalDegree ≤ D) (hp : ∀ e, ‖l.embedding (p.coeff e)‖ ≤ B)
    (hq : ∀ e, ‖l.embedding (q.coeff e)‖ ≤ C) (e : V →₀ ℕ) :
    ‖l.embedding ((p*q).coeff e)‖ ≤ (((D:ℝ)+1)^Fintype.card V * B) * C := by
  have hs : (p.support.card : ℝ) ≤ ((D:ℝ)+1)^Fintype.card V := by
    exact_mod_cast Q484.Quant.supportCardBound p hd
  conv_lhs => rw [MvPolynomial.as_sum p, Finset.sum_mul, MvPolynomial.coeff_sum, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => B*C) ?_).trans ?_)
  · intro d _
    rw [MvPolynomial.coeff_monomial_mul']
    split
    · rw [map_mul, norm_mul]
      exact mul_le_mul (hp _) (hq _) (norm_nonneg _) hB
    · rw [map_zero, norm_zero]
      exact mul_nonneg hB hC
  · rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (mul_nonneg hB hC)

private theorem polyOneArch (l : InfinitePlace F) (e : V →₀ ℕ) :
    ‖l.embedding ((1 : MvPolynomial V F).coeff e)‖ ≤ 1 := by
  by_cases h : e = 0
  · simp [h]
  · simp [MvPolynomial.coeff_one, h, Ne.symm h]

theorem polyWordArch {Ξ Y : Type} [Fintype Y] [DecidableEq Y]
    (l : InfinitePlace F) (A : Ξ → Matrix Y Y (MvPolynomial V F)) (L : List Ξ)
    {B : ℝ} {D : ℕ} (hB : 1 ≤ B)
    (hd : ∀ a ∈ L, ∀ i j, (A a i j).totalDegree ≤ D)
    (hb : ∀ a ∈ L, ∀ i j e, ‖l.embedding ((A a i j).coeff e)‖ ≤ B)
    (i j : Y) (e : V →₀ ℕ) :
    ‖l.embedding (((L.map A).prod i j).coeff e)‖ ≤
      (max 1 (Fintype.card Y : ℝ) * ((D:ℝ)+1)^Fintype.card V * B)^L.length := by
  have hb₀ : 0 ≤ B := zero_le_one.trans hB
  induction L generalizing i j e with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, List.length_nil, pow_zero]
    split
    · exact polyOneArch l e
    · simp
  | cons a L ih =>
    let R := max 1 (Fintype.card Y : ℝ) * ((D:ℝ)+1)^Fintype.card V * B
    have hr : 0 ≤ R := by unfold R; positivity
    have hq := ih (fun t ht => hd t (List.mem_cons_of_mem _ ht))
      (fun t ht => hb t (List.mem_cons_of_mem _ ht))
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, MvPolynomial.coeff_sum, map_sum,
      List.length_cons, pow_succ']
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _ =>
      polyMulArch l (A a i k) ((L.map A).prod k j) hb₀ (pow_nonneg hr L.length)
        (hd a (by simp) i k) (hb a (by simp) i k) (hq k j) e)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (Fintype.card Y : ℝ) * ((((D:ℝ)+1)^Fintype.card V * B) * R^L.length) ≤ R * R^L.length
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)) hb₀) (pow_nonneg hr _)

theorem polyTensorArch {T : Type} [Fintype T] (l : InfinitePlace F)
    (P : T → MvPolynomial V F) {B : ℝ} {D : ℕ} (hB : 1 ≤ B)
    (hd : ∀ t, (P t).totalDegree ≤ D) (hb : ∀ t e, ‖l.embedding ((P t).coeff e)‖ ≤ B)
    (e : V →₀ ℕ) :
    ‖l.embedding ((∏ t, P t).coeff e)‖ ≤ (((D:ℝ)+1)^Fintype.card V * B)^Fintype.card T := by
  have hb₀ : 0 ≤ B := zero_le_one.trans hB
  suffices ∀ s : Finset T, ∀ d, ‖l.embedding ((∏ t ∈ s, P t).coeff d)‖ ≤
      (((D:ℝ)+1)^Fintype.card V * B)^s.card by
    simpa only [Finset.card_univ] using this Finset.univ e
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro d
    rw [Finset.prod_empty, Finset.card_empty, pow_zero]
    exact polyOneArch l d
  | @insert t s ht ih =>
    intro d
    rw [Finset.prod_insert ht, Finset.card_insert_of_notMem ht, pow_succ']
    exact polyMulArch l _ _ hb₀ (by positivity) (hd t) (hb t) ih d

end Q484.Upper

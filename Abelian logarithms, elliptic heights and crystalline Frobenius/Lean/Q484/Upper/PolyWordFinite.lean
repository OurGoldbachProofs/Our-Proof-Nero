import Mathlib

namespace Q484.Upper
open NumberField MvPolynomial

variable {F V Ξ Y T : Type*} [Field F] [NumberField F]

private theorem finiteSumBound (l : FinitePlace F) (s : Finset T) (f : T → F)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ x, l (f x) ≤ B) : l (∑ x ∈ s, f x) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (map_add_le_max l _ _).trans (max_le (h a) ih)

private theorem finiteCoeffMul (l : FinitePlace F) (p q : MvPolynomial V F)
    {B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hp : ∀ e, l (p.coeff e) ≤ B) (hq : ∀ e, l (q.coeff e) ≤ C)
    (e : V →₀ ℕ) : l ((p*q).coeff e) ≤ B*C := by
  classical
  rw [coeff_mul]
  refine finiteSumBound l _ _ (mul_nonneg hb hc) ?_
  intro a
  rw [map_mul]
  exact mul_le_mul (hp _) (hq _) (l.val.nonneg _) hb

private theorem finiteCoeffOne (l : FinitePlace F) (e : V →₀ ℕ) :
    l ((1 : MvPolynomial V F).coeff e) ≤ 1 := by
  classical
  by_cases he : 0 = e <;> simp [coeff_one, he]

theorem polyWordFinite [Fintype Y] [DecidableEq Y] (l : FinitePlace F)
    (A : Ξ → Matrix Y Y (MvPolynomial V F)) (L : List Ξ)
    {B : ℝ} (hB : 1 ≤ B) (ha : ∀ x ∈ L, ∀ i j e, l ((A x i j).coeff e) ≤ B)
    (i j : Y) (e : V →₀ ℕ) :
    l (((L.map A).prod i j).coeff e) ≤ B ^ L.length := by
  classical
  have hb := zero_le_one.trans hB
  induction L generalizing i j e with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, Matrix.one_apply]
    split
    · exact finiteCoeffOne l e
    · simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, coeff_sum, List.length_cons, pow_succ']
    refine finiteSumBound l _ _ (mul_nonneg hb (pow_nonneg hb _)) ?_
    intro k
    exact finiteCoeffMul l _ _ hb (pow_nonneg hb _)
      (ha a (by simp) i k)
      (ih (fun x hx => ha x (List.mem_cons_of_mem _ hx)) k j) e

theorem polyTensorFinite [Fintype T] (l : FinitePlace F) (P : T → MvPolynomial V F)
    {B : ℝ} (hB : 1 ≤ B) (hp : ∀ t e, l ((P t).coeff e) ≤ B) (e : V →₀ ℕ) :
    l ((∏ t, P t).coeff e) ≤ B ^ Fintype.card T := by
  classical
  have hb := zero_le_one.trans hB
  suffices ∀ s : Finset T, ∀ a, l ((∏ t ∈ s, P t).coeff a) ≤ B ^ s.card by
    simpa only [Finset.card_univ] using this Finset.univ e
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a
    rw [Finset.prod_empty, Finset.card_empty, pow_zero]
    exact finiteCoeffOne l a
  | @insert t s ht ih =>
    intro a
    rw [Finset.prod_insert ht, Finset.card_insert_of_notMem ht, pow_succ']
    exact finiteCoeffMul l _ _ hb (pow_nonneg hb _) (hp t) ih a

end Q484.Upper

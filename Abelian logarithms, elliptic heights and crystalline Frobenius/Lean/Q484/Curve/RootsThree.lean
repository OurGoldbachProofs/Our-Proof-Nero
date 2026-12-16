import Mathlib

namespace Q484.Curve
open Polynomial Finset

variable {K : Type*} [Field K] [CharP K 3]

private theorem rootThreeCases (x : K) (h : x^5 = x^3 + 1) :
    (x^2+x-1 = 0 ∧ x^9 = x ∧ x^27 ≠ x) ∨
    (x^3-x^2+x+1 = 0 ∧ x^9 ≠ x ∧ x^27 = x) := by
  have c : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have nf : x^3 ≠ x := by
    intro e
    have a : x^5 = x^3 := by linear_combination x^2*e
    exact one_ne_zero (by linear_combination a - h)
  have f : (x^2+x-1)*(x^3-x^2+x+1) = 0 := by
    linear_combination h + x^2*c
  have frob9 : frobenius K 3 (x^3) = x^9 := by
    rw [frobenius_def, ← pow_mul]
  have frob27 : frobenius K 3 (x^9) = x^27 := by
    rw [frobenius_def, ← pow_mul]
  rcases mul_eq_zero.mp f with e | e
  · have a : x^3 = -x-1 := by linear_combination (x-1)*e + x*c
    have b : x^9 = x := by
      rw [← frob9, a, map_sub, map_neg, map_one, frobenius_def, a]
      ring
    exact .inl ⟨e,b,by rw [← frob27,b,frobenius_def]; exact nf⟩
  · have a : x^3 = x^2-x-1 := by linear_combination e
    have d : (x^3)^2 = -x-1 := by
      linear_combination (x^3+x^2-2)*e + (1+x-x^2)*c
    have b : x^9 = -x^2-1 := by
      rw [← frob9, a, map_sub, map_sub, map_one, map_pow, frobenius_def, d, a]
      ring
    have g : x^27 = x := by
      rw [← frob27, b, map_sub, map_neg, map_one, map_pow, frobenius_def, d]
      ring
    refine .inr ⟨e,?_,g⟩
    intro he
    rw [← frob27,he,frobenius_def] at g
    exact nf g

omit [CharP K 3] in
private theorem rootCountBound [DecidableEq K] {ι : Type*} [Fintype ι]
    (x : ι → K) (hi : Function.Injective x) (s : Finset ι)
    (p : K[X]) (n : ℕ) (hn : p ≠ 0) (hd : p.natDegree ≤ n)
    (he : ∀ i ∈ s, p.eval (x i) = 0) : s.card ≤ n := by
  refine le_trans (b := p.roots.toFinset.card) ?_ ?_
  · apply Finset.card_le_card_of_injOn x _ hi.injOn
    intro i h
    exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (he i h))
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hd)

theorem rootsThree [DecidableEq K] {ι : Type*} [Fintype ι] (hc : Fintype.card ι = 5)
    (x : ι → K) (hi : Function.Injective x) (hr : ∀ i, x i ^5 = x i ^3 + 1) :
    (univ.filter (fun i => x i ^ 9 = x i)).card = 2 ∧
    (univ.filter (fun i => x i ^ 27 = x i)).card = 3 := by
  classical
  have h2 : (univ.filter (fun i => x i ^ 9 = x i)).card ≤ 2 := by
    apply rootCountBound x hi _ (X^2+X-1)
    · intro e
      have h := congrArg (fun f : K[X] => f.eval 0) e
      simp at h
    · compute_degree!
    intro i h
    rcases rootThreeCases (x i) (hr i) with e | e
    · simpa using e.1
    · exact (e.2.1 (mem_filter.mp h).2).elim
  have h3 : (univ.filter (fun i => x i ^ 27 = x i)).card ≤ 3 := by
    apply rootCountBound x hi _ (X^3-X^2+X+1)
    · intro e
      have h := congrArg (fun f : K[X] => f.eval 0) e
      simp at h
    · compute_degree!
    intro i h
    rcases rootThreeCases (x i) (hr i) with e | e
    · exact (e.2.2 (mem_filter.mp h).2).elim
    · simpa using e.1
  have eq : univ.filter (fun i => ¬ x i ^ 9 = x i) =
      univ.filter (fun i => x i ^ 27 = x i) := by
    ext i
    rcases rootThreeCases (x i) (hr i) with e | e <;> simp [e.2.1,e.2.2]
  have total := card_filter_add_card_filter_not (s := univ) (fun i => x i ^ 9 = x i)
  rw [eq,card_univ,hc] at total
  omega

end Q484.Curve



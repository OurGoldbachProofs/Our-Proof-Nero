import Mathlib

namespace Q473Plus.Lie.Greenberg.MonicSyntax
open Polynomial

variable {A B D : Type*}

/-- Coefficients are ordered from constant to highest, with the leading
coefficient one supplied by the base case. -/
def horner (zero one x : B) (add mul : B → B → B) (lift : A → B) : List A → B
  | [] => add zero one
  | a :: l => add (lift a) (mul x (horner zero one x add mul lift l))

theorem map_horner (zero one x : B) (add mul : B → B → B) (lift : A → B)
    (f : B → D) (add' mul' : D → D → D)
    (ha : ∀ s t, f (add s t) = add' (f s) (f t))
    (hm : ∀ s t, f (mul s t) = mul' (f s) (f t)) (l : List A) :
    f (horner zero one x add mul lift l) =
      horner (f zero) (f one) (f x) add' mul' (f ∘ lift) l := by
  induction l with
  | nil => exact ha zero one
  | cons a l ih => rw [horner, ha, hm, ih]; rfl

variable [CommRing A]

noncomputable def poly (l : List A) : Polynomial A :=
  horner 0 1 X (· + ·) (· * ·) C l

theorem expansion (l : List A) (c : ℕ → A)
    (hc : ∀ i (h : i < l.length), l[i] = c i) :
    poly l = X ^ l.length + ∑ i ∈ Finset.range l.length, C (c i) * X ^ i := by
  induction l generalizing c with
  | nil => simp [poly, horner]
  | cons a l ih =>
    have h0 : a = c 0 := hc 0 (by simp)
    have hs : ∀ i (h : i < l.length), l[i] = c (i + 1) :=
      fun i h => hc (i + 1) (by simpa using h)
    change C a + X * poly l = _
    rw [ih (fun i => c (i+1)) hs, List.length_cons, Finset.sum_range_succ', h0,
      mul_add, Finset.mul_sum]
    simp only [pow_zero, mul_one, pow_succ]
    have hsum : (∑ i ∈ Finset.range l.length, X * (C (c (i + 1)) * X ^ i)) =
        ∑ i ∈ Finset.range l.length, C (c (i + 1)) * (X ^ i * X) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum]
    ring

theorem poly_formula (l : List A) :
    poly l = X ^ l.length + ∑ i : Fin l.length, C l[i.val] * X ^ i.val := by
  let c : ℕ → A := fun i => if h : i < l.length then l[i] else 0
  rw [expansion l c (by intro i hi; simp [c, hi]), ← Fin.sum_univ_eq_sum_range]
  simp [c]

theorem monic (l : List A) : (poly l).Monic := by
  rw [poly_formula]
  exact monic_X_pow_add (degree_sum_fin_lt (fun i : Fin l.length => l[i.val]))

theorem natDegree [Nontrivial A] (l : List A) : (poly l).natDegree = l.length := by
  rw [poly_formula, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt (fun i : Fin l.length => l[i.val])

theorem of_monic (p : Polynomial A) (hp : p.Monic) :
    poly ((List.range p.natDegree).map p.coeff) = p := by
  rw [expansion _ p.coeff (by intro i hi; simp), List.length_map, List.length_range]
  have h := p.as_sum_range_C_mul_X_pow
  rw [Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul, add_comm] at h
  exact h.symm

theorem iff_monic [Nontrivial A] (p : Polynomial A) :
    (∃ a l, poly (a :: l) = p) ↔ p.Monic ∧ 0 < p.natDegree := by
  constructor
  · rintro ⟨a,l,rfl⟩
    exact ⟨monic _, by rw [natDegree, List.length_cons]; omega⟩
  · rintro ⟨hp, hd⟩
    have h := of_monic p hp
    cases he : (List.range p.natDegree).map p.coeff with
    | nil =>
      have hz := congrArg List.length he
      simp only [List.length_map, List.length_range, List.length_nil] at hz
      omega
    | cons a l =>
      rw [he] at h
      exact ⟨a,l,h⟩

end Q473Plus.Lie.Greenberg.MonicSyntax

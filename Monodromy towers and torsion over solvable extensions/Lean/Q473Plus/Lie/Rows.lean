import Q473Plus.Lie.Grid
import Q473Plus.Lie.Quadrics

namespace Q473Plus.Lie.Grid

open Q473Plus.Effect.Atlas Q473Plus.Lie.Greenberg

abbrev Row (σ : Type) (n : ℕ) :=
  List (Formula ℤ σ × Option (Fin n) × Option (Fin n))

variable {σ : Type} {n : ℕ}

/-- Retain the order of the two factors. Repeated positions contribute
additively, including the homogeneous coordinate indexed by none. -/
def row : Row σ n → Option (Fin n) → Option (Fin n) → Formula ℤ σ
  | [], _, _ => .coeff 0
  | (a, r, c) :: l, i, j =>
    let b := row l i j
    if i = r ∧ j = c then .add a b else b

variable {R : Type*} [CommRing R]

noncomputable def termValue (ev : MvPolynomial σ ℤ →+* R) (q : R) (y : Fin n → R)
    (t : Formula ℤ σ × Option (Fin n) × Option (Fin n)) : R :=
  ev (poly id t.1) * t.2.1.elim q y * t.2.2.elim q y

noncomputable def rowValue (l : Row σ n) (ev : MvPolynomial σ ℤ →+* R) (q : R)
    (y : Fin n → R) : R :=
  (l.map (termValue ev q y)).sum

theorem row_cons (l : Row σ n) (ev : MvPolynomial σ ℤ →+* R)
    (a : Formula ℤ σ) (r c i j : Option (Fin n)) :
    ev (poly id (row ((a,r,c) :: l) i j)) =
      (if i = r then if j = c then ev (poly id a) else 0 else 0) +
        ev (poly id (row l i j)) := by
  by_cases hi : i = r <;> by_cases hj : j = c <;>
    simp [row, hi, hj, poly]

theorem form_row (l : Row σ n) (ev : MvPolynomial σ ℤ →+* R) (q : R)
    (y : Fin n → R) :
    form (fun i j => poly id (row l i j)) ev q y = rowValue l ev q y := by
  induction l with
  | nil => simp [form, row, poly, rowValue]
  | cons t l ih =>
    obtain ⟨a,r,c⟩ := t
    have h : rowValue ((a,r,c) :: l) ev q y =
        ev (poly id a) * r.elim q y * c.elim q y + rowValue l ev q y := by
      simp [rowValue, termValue]
    rw [h, ← ih]
    simp only [form, row_cons, add_mul, Finset.sum_add_distrib]
    congr 1
    simp [ite_mul]

theorem rowValue_append (l m : Row σ n) (ev : MvPolynomial σ ℤ →+* R) (q : R)
    (y : Fin n → R) :
    rowValue (l ++ m) ev q y = rowValue l ev q y + rowValue m ev q y := by
  simp [rowValue]

end Q473Plus.Lie.Grid

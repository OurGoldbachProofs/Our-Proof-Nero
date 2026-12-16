import Q484.CompareFull.TransportField

namespace Q484.OnePlaceFull
open Q484.CompareFull Q484.TraceNext MvPolynomial
open scoped Classical
set_option maxHeartbeats 2200000

variable {F K I G A V Ξ : Type} [Field F] [NormedField K]
    [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] [Fintype A] [DecidableEq A]
    (T Y : Type) [DecidableEq T] [DecidableEq Y]

local notation "Rows" => (Y × ((T × (I → G)) × (I → A)))

noncomputable def polynomialShift (i : I)
    (M : Matrix (A × G) (A × G) (MvPolynomial V F)) : Matrix Rows Rows (MvPolynomial V F) :=
  Matrix.of fun x y =>
    let a := originalEquiv T Y I G A x
    let b := originalEquiv T Y I G A y
    if a.1 = b.1 then
      if a.2.1 = b.2.1 then
        if ∀ j, j ≠ i → a.2.2 j = b.2.2 j then M (a.2.2 i) (b.2.2 i) else 0
      else 0
    else 0

theorem polynomialShift_eval (i : I)
    (M : Matrix (A × G) (A × G) (MvPolynomial V F)) (z : V → F) :
    (polynomialShift T Y i M).map (eval z) = fieldOriginalShift T Y i (M.map (eval z)) := by
  ext x y : 1
  simp only [polynomialShift,fieldOriginalShift,Matrix.map_apply,Matrix.of_apply]
  split_ifs <;> simp

theorem polynomialShift_degree (i : I)
    (M : Matrix (A × G) (A × G) (MvPolynomial V F)) {d : ℕ}
    (h : ∀ x y, (M x y).totalDegree ≤ d) (x y : Rows) :
    (polynomialShift T Y i M x y).totalDegree ≤ d := by
  simp only [polynomialShift,Matrix.of_apply]
  split_ifs <;> first | exact h _ _ | simp

theorem singleLetterError (embed : F →+* K) (x : V → K) {δ : ℝ} (hδ : 0 ≤ δ)
    (letters : Ξ → Matrix Rows Rows F) (poly : Ξ → Matrix Rows Rows (MvPolynomial V F))
    (shift : Ξ → Prop) (reg : Ξ → I)
    (left : ∀ l, shift l → ∃ (Z : Matrix (A × G) (A × G) F)
      (P : Matrix (A × G) (A × G) (MvPolynomial V F)),
      letters l = fieldOriginalShift T Y (reg l) Z ∧ poly l = polynomialShift T Y (reg l) P ∧
      ∀ i j, ‖embed (Z i j) - eval x (MvPolynomial.map embed (P i j))‖ ≤ δ)
    (right : ∀ l, ¬shift l → ∀ i j,
      embed (letters l i j) = eval x (MvPolynomial.map embed (poly l i j))) :
    ∀ l i j, ‖embed (letters l i j) - eval x (MvPolynomial.map embed (poly l i j))‖ ≤ δ := by
  intro l i j
  by_cases h : shift l
  · obtain ⟨Z,P,hz,hp,he⟩ := left l h
    rw [hz,hp]
    simp only [polynomialShift,fieldOriginalShift,Matrix.of_apply]
    split_ifs <;> first | exact he _ _ | simpa using hδ
  · rw [right l h,sub_self,norm_zero]
    exact hδ

#print axioms singleLetterError
end Q484.OnePlaceFull


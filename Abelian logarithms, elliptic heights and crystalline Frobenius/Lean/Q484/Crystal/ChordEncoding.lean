import Q484.Crystal.Chord

namespace Q484.Crystal
open MvPolynomial
noncomputable section

variable {B k : Type*} [CommRing B] [Field k]

/-- The first flag selects the source or image triple. The last flag
selects the abscissa or ordinate equation. -/
def chordPolynomial (W : WeierstrassCurve B) (b : Bool) (i : Bool) :
    MvPolynomial (Bool × Fin 3 × Bool) B :=
  let x : MvPolynomial (Bool × Fin 3 × Bool) B := X (b,0,false)
  let y : MvPolynomial (Bool × Fin 3 × Bool) B := X (b,0,true)
  let u : MvPolynomial (Bool × Fin 3 × Bool) B := X (b,1,false)
  let v : MvPolynomial (Bool × Fin 3 × Bool) B := X (b,1,true)
  let r : MvPolynomial (Bool × Fin 3 × Bool) B := X (b,2,false)
  let t : MvPolynomial (Bool × Fin 3 × Bool) B := X (b,2,true)
  if i then (t + y + C W.a₁ * r + C W.a₃) * (x-u) - (y-v) * (x-r)
  else (r + C W.a₂ + x + u) * (x-u)^2 - ((y-v)^2 + C W.a₁ * (y-v) * (x-u))

theorem chordPolynomial_iff (W : WeierstrassCurve B) (s : B →+* k)
    (z : Bool × Fin 3 × Bool → k) (b : Bool) :
    (∀ i, eval z (MvPolynomial.map s (chordPolynomial W b i)) = 0) ↔
      chordEquations (W.map s).toAffine (z (b,0,false)) (z (b,0,true))
        (z (b,1,false)) (z (b,1,true)) (z (b,2,false)) (z (b,2,true)) := by
  rw [Bool.forall_bool]
  simp only [chordPolynomial, Bool.false_eq_true, ↓reduceIte, map_sub, map_mul,
    map_add, map_pow, map_X, map_C, eval_X, eval_C, sub_eq_zero, chordEquations]
  rfl

theorem affine_chord_iff [DecidableEq k] (E : WeierstrassCurve.Affine k)
    (x y z : E.Point) (hx : x ∈ affineOpen E) (hy : y ∈ affineOpen E)
    (hz : z ∈ affineOpen E) (hne : affineCoords E x false ≠ affineCoords E y false) :
    x + y = z ↔ chordEquations E (affineCoords E x false) (affineCoords E x true)
      (affineCoords E y false) (affineCoords E y true)
      (affineCoords E z false) (affineCoords E z true) := by
  cases x with
  | zero => exact (hx rfl).elim
  | some a b hp =>
    cases y with
    | zero => exact (hy rfl).elim
    | some c d hq =>
      cases z with
      | zero => exact (hz rfl).elim
      | some r t hr => exact chord_add_iff hp hq hr hne

end
end Q484.Crystal

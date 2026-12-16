import Q484.Crystal.ChordEncoding

namespace Q484.Crystal
open MvPolynomial
noncomputable section

variable {B k : Type*} [CommRing B] [Field k] {n : ℕ}

theorem signed_affine (E : WeierstrassCurve.Affine k) (x : E.Point)
    (hx : x ∈ affineOpen E) (b : Bool) :
    (if b then -x else x) ∈ affineOpen E := by
  cases x with
  | zero => exact (hx rfl).elim
  | some r t h => cases b <;> intro he <;> cases he

theorem signed_abscissa (E : WeierstrassCurve.Affine k) (x : E.Point) (b : Bool) :
    affineCoords E (if b then -x else x) false = affineCoords E x false := by
  cases x <;> cases b <;> rfl

theorem signed_ordinate (E : WeierstrassCurve.Affine k) (x : E.Point)
    (hx : x ∈ affineOpen E) (b : Bool) :
    affineCoords E (if b then -x else x) true =
      if b then -affineCoords E x true - E.a₁ * affineCoords E x false - E.a₃
      else affineCoords E x true := by
  cases x with
  | zero => exact (hx rfl).elim
  | some r t h => cases b <;> rfl

def wordChord (W : WeierstrassCurve B) (u : Fin n → Fin 3 × Bool) (i : Fin n × Bool) :
    MvPolynomial ((Fin 3 ⊕ Fin (n+1)) × Bool) B :=
  let x : MvPolynomial ((Fin 3 ⊕ Fin (n+1)) × Bool) B := X (.inr i.1.castSucc,false)
  let y : MvPolynomial ((Fin 3 ⊕ Fin (n+1)) × Bool) B := X (.inr i.1.castSucc,true)
  let p : MvPolynomial ((Fin 3 ⊕ Fin (n+1)) × Bool) B := X (.inl (u i.1).1,false)
  let q : MvPolynomial ((Fin 3 ⊕ Fin (n+1)) × Bool) B := X (.inl (u i.1).1,true)
  let v := if (u i.1).2 then -q - C W.a₁ * p - C W.a₃ else q
  let r : MvPolynomial ((Fin 3 ⊕ Fin (n+1)) × Bool) B := X (.inr i.1.succ,false)
  let t : MvPolynomial ((Fin 3 ⊕ Fin (n+1)) × Bool) B := X (.inr i.1.succ,true)
  if i.2 then (t + y + C W.a₁ * r + C W.a₃) * (x-p) - (y-v) * (x-r)
  else (r + C W.a₂ + x + p) * (x-p)^2 - ((y-v)^2 + C W.a₁ * (y-v) * (x-p))

def wordDomain (u : Fin n → Fin 3 × Bool) :
    MvPolynomial ((Fin 3 ⊕ Fin (n+1)) × Bool) B :=
  ∏ i : Fin n, (X (.inr i.castSucc,false) - X (.inl (u i).1,false))

theorem wordChord_iff [DecidableEq k] (s : B →+* k) (W : WeierstrassCurve B)
    (u : Fin n → Fin 3 × Bool) (z : (Fin 3 ⊕ Fin (n+1)) × Bool → k)
    (x : Fin 3 → (W.map s).toAffine.Point) (a : Fin (n+1) → (W.map s).toAffine.Point)
    (hx : ∀ i, x i ∈ affineOpen (W.map s).toAffine)
    (ha : ∀ i, a i ∈ affineOpen (W.map s).toAffine)
    (ex : ∀ i j, affineCoords (W.map s).toAffine (x i) j = z (.inl i,j))
    (ea : ∀ i j, affineCoords (W.map s).toAffine (a i) j = z (.inr i,j)) :
    ((∀ i, eval z (MvPolynomial.map s (wordChord W u i)) = 0) ∧
      eval z (MvPolynomial.map s (wordDomain (B := B) u)) ≠ 0) ↔
      ∀ i : Fin n, a i.castSucc + (if (u i).2 then -x (u i).1 else x (u i).1) = a i.succ ∧
        affineCoords (W.map s).toAffine (a i.castSucc) false ≠
          affineCoords (W.map s).toAffine (if (u i).2 then -x (u i).1 else x (u i).1) false := by
  let E := (W.map s).toAffine
  let y := fun i : Fin n => if (u i).2 then -x (u i).1 else x (u i).1
  have hd : eval z (MvPolynomial.map s (wordDomain (B := B) u)) ≠ 0 ↔
      ∀ i : Fin n, affineCoords E (a i.castSucc) false ≠ affineCoords E (y i) false := by
    simp only [wordDomain, map_prod, map_sub, map_X, eval_X, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_const, sub_ne_zero, E, y, signed_abscissa, ea, ex]
  have step (i : Fin n)
      (h : affineCoords E (a i.castSucc) false ≠ affineCoords E (y i) false) :
      (∀ j, eval z (MvPolynomial.map s (wordChord W u (i,j))) = 0) ↔
        a i.castSucc + y i = a i.succ := by
    rw [affine_chord_iff E _ _ _ (ha _) (signed_affine E _ (hx _) _) (ha _) h,
      Bool.forall_bool]
    simp only [wordChord, chordEquations, E, y, signed_abscissa, signed_ordinate _ _ (hx _),
      ea, ex, Bool.false_eq_true, ↓reduceIte, apply_ite, map_neg, map_sub, map_mul,
      map_add, map_pow, map_X, map_C, eval_X, eval_C, sub_eq_zero]
    rfl
  rw [hd]
  constructor
  · rintro ⟨hc, hn⟩ i
    exact ⟨(step i (hn i)).mp (fun j => hc (i,j)), hn i⟩
  · intro h
    refine ⟨?_, fun i => (h i).2⟩
    rintro ⟨i,j⟩
    exact (step i (h i).2).mpr (h i).1 j

end
end Q484.Crystal

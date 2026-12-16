import Q484.Compression.ModeProduct
import Q484.Compression.ModeChain

namespace Q484.Compression
open scoped Kronecker
open Q484.Tensor

variable {J X P A I L S W : Type*} [Fintype X] [Fintype J] [Fintype P]
  [Fintype A] [Fintype I] [DecidableEq X] [DecidableEq J] [DecidableEq P]
  [DecidableEq A] [DecidableEq I]

theorem mode_grid
    (i : J → Matrix (I × A) X ℂ) (p : J → Matrix X (I × A) ℂ)
    (hp : ∀ j, p j * i j = 1)
    (T : L → Matrix ((J → X) × P) ((J → X) × P) ℂ)
    (B : L → J → Matrix X X ℂ) (d : L → J → A → ℂ) (Q : L → Matrix P P ℂ)
    (r : L → J → ℕ)
    (hb : ∀ l j, (i j * B l j * p j -
      Matrix.diagonal (fun y : I × A => d l j y.2)).rank ≤ r l j)
    (terms : S → List (ℂ × List L)) (R : S → Matrix ((J → X) × P) ((J → X) × P) ℂ)
    (out : Matrix W ((J → X) × P) ℂ) (input : Matrix ((J → X) × P) W ℂ) :
    let E := modeTupleEquiv J I A
    let cost := fun l => (T l - piMatrix (B l) ⊗ₖ Q l).rank +
      (∑ j, r l j * ∏ _k ∈ Finset.univ.erase j, Fintype.card (I × A)) * Fintype.card P
    let main := fun s => repeatedBlock (J → I) (Matrix.blockDiagonal
      (fun a : J → A => station (fun l => (∏ j, d l j (a j)) • Q l) (terms s)))
    ∃ D : S → Matrix ((P × (J → A)) × (J → I)) ((P × (J → A)) × (J → I)) ℂ,
      (∀ s, (D s).rank ≤ (R s).rank +
        (((terms s).map fun t => if t.2.isEmpty then
          Fintype.card ((P × (J → A)) × (J → I)) - Fintype.card ((J → X) × P) else 0).sum +
          ((terms s).map fun t => (t.2.map cost).sum).sum)) ∧
      ∀ w : List S, out * modeReturn E (piMatrix p) P *
        (w.map fun s => main s + D s).prod * (modeLift E (piMatrix i) P * input) =
        out * (w.map fun s => station T (terms s) + R s).prod * input := by
  intro E cost main
  let v := fun l (a : J → A) => ∏ j, d l j (a j)
  obtain ⟨D,hr,hw⟩ := mode_chain E (piMatrix i) (piMatrix p)
    (mode_product_pair i p hp) T (fun l => piMatrix (B l)) v Q terms R out input
  refine ⟨D,fun s => (hr s).trans ?_,hw⟩
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  let c := fun l => (T l - piMatrix (B l) ⊗ₖ Q l).rank +
    (piMatrix i * piMatrix (B l) * piMatrix p -
      Matrix.diagonal (fun y => v l (E.symm y).2)).rank * Fintype.card P
  have aux (w : List L) : (w.map c).sum ≤ (w.map cost).sum := by
    induction w with
    | nil => exact le_rfl
    | cons l w ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (Nat.add_le_add le_rfl
        (Nat.mul_le_mul_right _ (mode_product_rank i p (B l) (d l) (r l) (hb l)))) ih
  induction (terms s) with
  | nil => exact le_rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (aux t.2) ih

end Q484.Compression


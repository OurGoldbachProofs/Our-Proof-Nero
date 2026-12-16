import Q484.Compression.ModeProduct
import Q484.Compression.JetChain

namespace Q484.Compression
open scoped Kronecker
open Q484.Tensor

variable {J X P A I L S W η : Type*} [Fintype X] [Fintype J] [Fintype P]
  [Fintype A] [Fintype I] [DecidableEq X] [DecidableEq J] [DecidableEq P]
  [DecidableEq A] [DecidableEq I]

set_option maxHeartbeats 500000 in
theorem jet_grid
    (i : J → Matrix (I × A) X ℂ) (p : J → Matrix X (I × A) ℂ)
    (hp : ∀ j, p j * i j = 1)
    (T : L → Matrix ((J → X) × P) ((J → X) × P) ℂ)
    (indices : L → Finset η) (B : L → η → J → Matrix X X ℂ) (d : L → η → J → A → ℂ) (Q : L → η → Matrix P P ℂ)
    (r : L → η → J → ℕ)
    (hb : ∀ l k j, (i j * B l k j * p j -
      Matrix.diagonal (fun y : I × A => d l k j y.2)).rank ≤ r l k j)
    (terms : S → List (ℂ × List L)) (R : S → Matrix ((J → X) × P) ((J → X) × P) ℂ)
    (out : Matrix W ((J → X) × P) ℂ) (input : Matrix ((J → X) × P) W ℂ) :
    let E := modeTupleEquiv J I A
    let cost := fun l => (T l - ∑ k ∈ indices l, piMatrix (B l k) ⊗ₖ Q l k).rank +
      ∑ k ∈ indices l, (∑ j, r l k j * ∏ _k ∈ Finset.univ.erase j, Fintype.card (I × A)) * (Q l k).rank
    let main := fun s => repeatedBlock (J → I) (Matrix.blockDiagonal
      (fun a : J → A => station (fun l => ∑ k ∈ indices l, (∏ j, d l k j (a j)) • Q l k) (terms s)))
    ∃ D : S → Matrix ((P × (J → A)) × (J → I)) ((P × (J → A)) × (J → I)) ℂ,
      (∀ s, (D s).rank ≤ (R s).rank +
        (((terms s).map fun t => if t.2.isEmpty then
          Fintype.card ((P × (J → A)) × (J → I)) - Fintype.card ((J → X) × P) else 0).sum +
          ((terms s).map fun t => (t.2.map cost).sum).sum)) ∧
      ∀ w : List S, out * modeReturn E (piMatrix p) P *
        (w.map fun s => main s + D s).prod * (modeLift E (piMatrix i) P * input) =
        out * (w.map fun s => station T (terms s) + R s).prod * input := by
  intro E cost main
  let v := fun l k (a : J → A) => ∏ j, d l k j (a j)
  obtain ⟨D,hr,hw⟩ := jet_mode_chain E (piMatrix i) (piMatrix p)
    (mode_product_pair i p hp) T indices (fun l k => piMatrix (B l k)) v Q terms R out input
  refine ⟨D,fun s => (hr s).trans ?_,hw⟩
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  let c := fun l => (T l - ∑ k ∈ indices l, piMatrix (B l k) ⊗ₖ Q l k).rank +
    ∑ k ∈ indices l, (piMatrix i * piMatrix (B l k) * piMatrix p -
      Matrix.diagonal (fun y => v l k (E.symm y).2)).rank * (Q l k).rank
  have aux (w : List L) : (w.map c).sum ≤ (w.map cost).sum := by
    induction w with
    | nil => exact le_rfl
    | cons l w ih =>
      simp only [List.map_cons, List.sum_cons]
      refine Nat.add_le_add (Nat.add_le_add le_rfl ?_) ih
      exact Finset.sum_le_sum fun k _ =>
        Nat.mul_le_mul_right _ (mode_product_rank i p (B l k) (d l k) (r l k) (hb l k))
  induction (terms s) with
  | nil => exact le_rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (aux t.2) ih

end Q484.Compression

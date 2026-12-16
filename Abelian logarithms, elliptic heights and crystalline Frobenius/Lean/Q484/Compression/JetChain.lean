import Q484.Compression.JetCost

namespace Q484.Compression
open scoped Kronecker
open Q484.Tensor
variable {X Y P A I L S W η : Type*} [Fintype X] [Fintype Y] [Fintype P]
  [Fintype A] [Fintype I] [DecidableEq X] [DecidableEq Y] [DecidableEq P]
  [DecidableEq A] [DecidableEq I]

set_option maxHeartbeats 500000 in
theorem jet_mode_chain (E : I × A ≃ Y) (i : Matrix Y X ℂ) (p : Matrix X Y ℂ) (hp : p * i = 1)
    (T : L → Matrix (X × P) (X × P) ℂ) (indices : L → Finset η) (B : L → η → Matrix X X ℂ)
    (d : L → η → A → ℂ) (Q : L → η → Matrix P P ℂ)
    (terms : S → List (ℂ × List L)) (R : S → Matrix (X × P) (X × P) ℂ)
    (out : Matrix W (X × P) ℂ) (input : Matrix (X × P) W ℂ) :
    let cost := fun l => (T l - ∑ j ∈ indices l, B l j ⊗ₖ Q l j).rank +
      ∑ j ∈ indices l, (i * B l j * p - Matrix.diagonal (fun y => d l j (E.symm y).2)).rank * (Q l j).rank
    let main := fun s => repeatedBlock I (Matrix.blockDiagonal
      (fun a => station (fun l => ∑ j ∈ indices l, d l j a • Q l j) (terms s)))
    ∃ D : S → Matrix ((P × A) × I) ((P × A) × I) ℂ,
      (∀ s, (D s).rank ≤ (R s).rank +
        (((terms s).map fun t => if t.2.isEmpty then
          Fintype.card ((P × A) × I) - Fintype.card (X × P) else 0).sum +
          ((terms s).map fun t => (t.2.map cost).sum).sum)) ∧
      ∀ w : List S, out * modeReturn E p P *
        (w.map fun s => main s + D s).prod * (modeLift E i P * input) =
        out * (w.map fun s => station T (terms s) + R s).prod * input := by
  intro cost main
  have h := mode_pair (P := P) E i p hp
  obtain ⟨D,hr,hw⟩ := compress_chain (modeLift E i P) (modeReturn E p P) h T
    (fun l a => ∑ j ∈ indices l, d l j a • Q l j) terms R out input
  refine ⟨D,fun s => (hr s).trans ?_,hw⟩
  rw [rank_projection_sub_one _ _ h]
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  have aux (w : List L) :
      (w.map fun l => (modeLift E i P * T l * modeReturn E p P -
        repeatedBlock I (Matrix.blockDiagonal fun a => ∑ j ∈ indices l, d l j a • Q l j)).rank).sum ≤
        (w.map cost).sum := by
    induction w with
    | nil => exact le_rfl
    | cons l w ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (jet_mode_cost E i p (T l) (indices l) (B l) (d l) (Q l)) ih
  induction (terms s) with
  | nil => exact le_rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (aux t.2) ih

end Q484.Compression



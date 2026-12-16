import Q484.Compression.ModeProduct
import Q484.Compression.JetCanonical
import Q484.Compression.BoundedMode
import Q484.Compression.ProductBounds
import Q484.Compression.CorrectionBounds

namespace Q484.Compression
open scoped Kronecker
open Q484.Tensor

variable {J X P A I L S W η : Type*} [Fintype X] [Fintype J] [Fintype P]
  [Fintype A] [Fintype I] [DecidableEq X] [DecidableEq J] [DecidableEq P]
  [DecidableEq A] [DecidableEq I]

set_option maxHeartbeats 1000000 in
theorem bounded_jet_grid
    (i : J → Matrix (I × A) X ℂ) (p : J → Matrix X (I × A) ℂ)
    (hp : ∀ j, p j * i j = 1)
    (T : L → Matrix ((J → X) × P) ((J → X) × P) ℂ)
    (indices : L → Finset η) (B : L → η → J → Matrix X X ℂ) (d : L → η → J → A → ℂ) (Q : L → η → Matrix P P ℂ)
    (r : L → η → J → ℕ)
    (hb : ∀ l k j, (i j * B l k j * p j -
      Matrix.diagonal (fun y : I × A => d l k j y.2)).rank ≤ r l k j)
    (terms : S → List (ℂ × List L)) (R : S → Matrix ((J → X) × P) ((J → X) × P) ℂ)
    (out : Matrix W ((J → X) × P) ℂ) (input : Matrix ((J → X) × P) W ℂ)
    {U V : J → ℝ} {a b c d0 : ℝ}
    (hi : ∀ j y x, ‖i j y x‖ ≤ U j) (hq : ∀ j x y, ‖p j x y‖ ≤ V j)
    (ho : ∀ w x, ‖out w x‖ ≤ a) (hu : ∀ x w, ‖input x w‖ ≤ b)
    (hc : ∀ s x y, ‖(station T (terms s) + R s) x y‖ ≤ c) :
    let E := modeTupleEquiv J I A
    let cost := fun l => (T l - ∑ k ∈ indices l, piMatrix (B l k) ⊗ₖ Q l k).rank +
      ∑ k ∈ indices l, (∑ j, r l k j * ∏ _k ∈ Finset.univ.erase j, Fintype.card (I × A)) * (Q l k).rank
    let main := fun s => repeatedBlock (J → I) (Matrix.blockDiagonal
      (fun a : J → A => station (fun l => ∑ k ∈ indices l, (∏ j, d l k j (a j)) • Q l k) (terms s)))
    let D := fun s => modeLift E (piMatrix i) P * (station T (terms s) + R s) *
      modeReturn E (piMatrix p) P - main s
    (∀ s x y, ‖main s x y‖ ≤ d0) →
      (∀ w y, ‖(out * modeReturn E (piMatrix p) P) w y‖ ≤
        (Fintype.card ((J → X) × P) : ℝ) * (a * ∏ j, V j)) ∧
      (∀ y w, ‖(modeLift E (piMatrix i) P * input) y w‖ ≤
        (Fintype.card ((J → X) × P) : ℝ) * ((∏ j, U j) * b)) ∧
      (∀ s x y, ‖D s x y‖ ≤ (Fintype.card ((J → X) × P) : ℝ)^2 *
        (∏ j, U j) * c * (∏ j, V j) + d0) ∧
      (∀ s, (D s).rank ≤ (R s).rank +
        (((terms s).map fun t => if t.2.isEmpty then
          Fintype.card ((P × (J → A)) × (J → I)) - Fintype.card ((J → X) × P) else 0).sum +
          ((terms s).map fun t => (t.2.map cost).sum).sum)) ∧
      ∀ w : List S, out * modeReturn E (piMatrix p) P *
        (w.map fun s => main s + D s).prod * (modeLift E (piMatrix i) P * input) =
        out * (w.map fun s => station T (terms s) + R s).prod * input := by
  intro E cost main D hd
  have hi' := piMatrix_norm_le (M := i) hi
  have hp' := piMatrix_norm_le (M := p) hq
  refine ⟨output_modeReturn_entry E (piMatrix p) P out ho hp',
    modeLift_input_entry E (piMatrix i) P input hi' hu, ?_,
    jet_canonical i p hp T indices B d Q r hb terms R out input⟩
  intro s
  exact correction_entry_bound _ _ _ _ (modeLift_entry E (piMatrix i) P hi')
    (hc s) (modeReturn_entry E (piMatrix p) P hp') (hd s)

end Q484.Compression

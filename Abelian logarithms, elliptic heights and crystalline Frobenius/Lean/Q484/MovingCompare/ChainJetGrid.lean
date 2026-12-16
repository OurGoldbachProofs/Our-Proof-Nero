import Q484.MovingCompare.ChainJet
import Q484.Compression.BoundedJet

namespace Q484.MovingCompare
set_option maxRecDepth 8192
open scoped Kronecker
open Q484.Tensor Q484.Compression Q484.Upper

variable {J X P A I L S η : Type} [Fintype X] [Fintype J] [Fintype P]
  [Fintype A] [Fintype I] [DecidableEq X] [DecidableEq J] [DecidableEq P]
  [DecidableEq A] [DecidableEq I]

set_option maxHeartbeats 4000000 in
theorem jetRound_of_grid [Nonempty I] {s dim ρ : ℕ}
    (i : J → Matrix (I × A) X ℂ) (p : J → Matrix X (I × A) ℂ)
    (hp : ∀ j, p j * i j = 1)
    (T : L → Matrix ((J → X) × P) ((J → X) × P) ℂ)
    (indices : L → Finset η) (B : L → η → J → Matrix X X ℂ) (d : L → η → J → A → ℂ) (Q : L → η → Matrix P P ℂ)
    (r : L → η → J → ℕ)
    (hb : ∀ l k j, (i j * B l k j * p j -
      Matrix.diagonal (fun y : I × A => d l k j y.2)).rank ≤ r l k j)
    (terms : S → List (ℂ × List L)) (R : S → Matrix ((J → X) × P) ((J → X) × P) ℂ)
    (out : Matrix (ChainEnd s dim) ((J → X) × P) ℂ) (input : Matrix ((J → X) × P) (ChainEnd s dim) ℂ)
    {U V : J → ℝ} {a b c d0 : ℝ}
    (hi : ∀ j y x, ‖i j y x‖ ≤ U j) (hq : ∀ j x y, ‖p j x y‖ ≤ V j)
    (ho : ∀ w x, ‖out w x‖ ≤ a) (hu : ∀ x w, ‖input x w‖ ≤ b)
    (word : (Fin s → Fin 2) → List S) (label : (Fin s → Fin 2) → ℕ → S)
    (hw : ∀ w, word w = (List.range s).reverse.map (label w))
    (hc : ∀ s x y, ‖(station T (terms s) + R s) x y‖ ≤ c) :

    let cost := fun l => (T l - ∑ k ∈ indices l, piMatrix (B l k) ⊗ₖ Q l k).rank +
      ∑ k ∈ indices l, (∑ j, r l k j * ∏ _k ∈ Finset.univ.erase j, Fintype.card (I × A)) * (Q l k).rank
    let main := fun s => repeatedBlock (J → I) (Matrix.blockDiagonal
      (fun a : J → A => station (fun l => ∑ k ∈ indices l, (∏ j, d l k j (a j)) • Q l k) (terms s)))
    let C := (Fintype.card ((J → X) × P) : ℝ)^2 * (∏ j, U j) * c * (∏ j, V j) + d0
    (∀ z x y, ‖main z x y‖ ≤ d0) → 0 ≤ C →
    (∀ z, (R z).rank +
      (((terms z).map fun t => if t.2.isEmpty then
        Fintype.card ((P × (J → A)) × (J → I)) - Fintype.card ((J → X) × P) else 0).sum +
        ((terms z).map fun t => (t.2.map cost).sum).sum) ≤ ρ) →
    JetRound (orbitSlice (fun z => station T (terms z) + R z) word out input)
      label (Fintype.card (J → A)) ρ (J → I) P
      ((Fintype.card ((J → X) × P) : ℝ) * (a * ∏ j, V j))
      ((Fintype.card ((J → X) × P) : ℝ) * ((∏ j, U j) * b)) C d0 := by
  intro cost main C hd hC hr
  let E := modeTupleEquiv J I A
  let M := fun z (a : J → A) => station
    (fun l => ∑ k ∈ indices l, (∏ j, d l k j (a j)) • Q l k) (terms z)
  let Z := fun z => modeLift E (piMatrix i) P * (station T (terms z) + R z) *
    modeReturn E (piMatrix p) P - main z
  let left := out * modeReturn E (piMatrix p) P
  let right := modeLift E (piMatrix i) P * input
  obtain ⟨hl,hright,hz,hρ,he⟩ :=
    bounded_jet_grid i p hp T indices B d Q r hb terms R out input hi hq ho hu hc hd
  have eq : orbitSlice (fun z => main z + Z z) word left right =
      orbitSlice (fun z => station T (terms z) + R z) word out input := by
    funext k
    let j := sliceIndex s dim k
    exact congrArg (fun m : Matrix (ChainEnd s dim) (ChainEnd s dim) ℂ =>
      m j.2.1 j.2.2) (he (word j.1))
  rw [← eq]
  exact jetRound_of_repeated M Z word left right label hw hl hright hC hz
    (fun z => (hρ z).trans (hr z)) hd

end Q484.MovingCompare

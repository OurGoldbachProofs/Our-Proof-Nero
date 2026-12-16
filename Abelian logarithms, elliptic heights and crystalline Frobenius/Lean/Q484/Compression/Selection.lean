import Q484.Compression.ProductChain

namespace Q484.Compression

variable {J L S E : Type*} [Fintype J] [DecidableEq J]
    {X Y : J → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

set_option maxHeartbeats 1000000 in
theorem select_chain
    (B : L → ∀ j, Matrix (X j) (X j) ℂ)
    (d : L → ∀ j, Y j → ℂ) (r : L → J → ℕ)
    (h : ∀ j, ∃ i : Matrix (Y j) (X j) ℂ, ∃ p : Matrix (X j) (Y j) ℂ,
      p * i = 1 ∧ ∀ l, (i * B l j * p - Matrix.diagonal (d l j)).rank ≤ r l j)
    (terms : S → List (ℂ × List L))
    (out : Matrix E (∀ j, X j) ℂ) (input : Matrix (∀ j, X j) E ℂ) :
    let cost := fun l => ∑ j, r l j * ∏ k ∈ Finset.univ.erase j, Fintype.card (Y k)
    let original := fun s => station (fun l => piMatrix (B l)) (terms s)
    let main := fun s => station
      (fun l => Matrix.diagonal (fun y : ∀ j, Y j => ∏ j, d l j (y j))) (terms s)
    ∃ left : Matrix E (∀ j, Y j) ℂ, ∃ right : Matrix (∀ j, Y j) E ℂ,
    ∃ correction : S → Matrix (∀ j, Y j) (∀ j, Y j) ℂ,
    (∀ s, (correction s).rank ≤
      ((terms s).map fun t => if t.2.isEmpty then
        Fintype.card (∀ j, Y j) - Fintype.card (∀ j, X j) else 0).sum +
      ((terms s).map fun t => (t.2.map cost).sum).sum) ∧
    ∀ w : List S, left * (w.map fun s => main s + correction s).prod * right =
      out * (w.map original).prod * input := by
  intro cost original main
  choose i p hp hb using h
  obtain ⟨hr,hw⟩ := product_chain i p hp B d r (fun l j => hb j l) terms out input
  refine ⟨out * piMatrix p, piMatrix i * input,
    fun s => piMatrix i * original s * piMatrix p - main s, hr, ?_⟩
  intro w
  have e (s : S) : main s + (piMatrix i * original s * piMatrix p - main s) =
      piMatrix i * original s * piMatrix p := by abel
  simp only [e]
  exact hw w

end Q484.Compression

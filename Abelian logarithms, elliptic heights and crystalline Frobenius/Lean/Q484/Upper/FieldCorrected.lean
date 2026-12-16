import Q484.Upper.CorrectedChain
import Q484.Upper.FieldSlice

namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Quant

variable {J L S : Type} [Fintype J] [DecidableEq J]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
  [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- Embed the original field-valued product chain before the approximation.
The base array is independent of the chosen conjugate. -/
theorem fieldCorrectedChain {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {s d : ℕ}
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K)
    (U : L → ∀ j, Matrix (X j) (X j) K)
    (V : L → ∀ j, Matrix (X j) (X j) ℂ)
    (terms : S → List (K × List L)) (word : (Fin s → Fin 2) → List S)
    (out : Matrix (ChainEnd s d) (∀ j, X j) K)
    (input : Matrix (∀ j, X j) (ChainEnd s d) K)
    (corr : S → Matrix (∀ j, X j) (∀ j, X j) K)
    (b δ : J → ℝ) (R P C loss precision : ℝ)
    (hB : 1 ≤ ∏ j, b j) (hd : 0 ≤ ∑ j, δ j) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (h : ∀ l j x y, entryApprox (b j) (δ j * b j) ((orbitEmbedding τ g) (U l j x y)) (V l j x y))
    (T : ℝ) (hT : ∀ a x y, ‖orbitEmbedding τ g (corr a x y)‖ ≤ T)
    (hR : P * (∏ j, b j) + T ≤ R)
    (ho : ∀ x y, ‖orbitEmbedding τ g (out x y)‖ ≤ R) (hi : ∀ x y, ‖orbitEmbedding τ g (input x y)‖ ≤ R)
    (hs : ∀ a, stationCost (Fintype.card (∀ j, X j)) (∏ j, b j) ((terms a).map fun c => (orbitEmbedding τ g c.1, c.2)) ≤ P)
    (hw : ∀ w, (Fintype.card (∀ j, X j) : ℝ) * R *
      ((Fintype.card (∀ j, X j) : ℝ) ^ (word w).length * ((word w).length + 1 : ℕ) *
        R ^ (word w).length) * P ≤ C)
    (hcost : (Fintype.card (Entry s d) : ℝ) * C ≤ (2 : ℝ) ^ loss)
    (hprec : ((∑ j, δ j) * ∏ j, b j) * (2 : ℝ)^loss ≤ (2 : ℝ)^(-precision))
    (f : L → ∀ j, Y j → ℂ) (r : L → J → ℕ) (I Q : J → ℝ) (D : ℝ)
    (sel : ∀ j, ∃ i : Matrix (Y j) (X j) ℂ, ∃ p : Matrix (X j) (Y j) ℂ,
      p * i = 1 ∧ (∀ x y, ‖i x y‖ ≤ I j) ∧ (∀ x y, ‖p x y‖ ≤ Q j) ∧
      ∀ l, (i * V l j * p - Matrix.diagonal (f l j)).rank ≤ r l j) :
    let σ := (orbitEmbedding τ g).toRingHom
    let base := fieldArray (fun l => fieldProduct (U l)) terms corr word out input
    let coeff := fun a => (terms a).map fun c => (σ c.1, c.2)
    let cost := fun l => ∑ j, r l j * ∏ k ∈ Finset.univ.erase j, Fintype.card (Y k)
    let main := fun a => station
      (fun l => Matrix.diagonal (fun y : ∀ j, Y j => ∏ j, f l j (y j))) (coeff a)
    let model := orbitSlice (fun a => station (fun l => piMatrix (V l)) (coeff a) + (corr a).map σ)
      word (out.map σ) (input.map σ)
    (∀ a x y, ‖main a x y‖ ≤ D) →
    Nonempty (ChainData τ g base model precision) ∧
    ∃ left : Matrix (ChainEnd s d) (∀ j, Y j) ℂ,
    ∃ right : Matrix (∀ j, Y j) (ChainEnd s d) ℂ,
    ∃ correction : S → Matrix (∀ j, Y j) (∀ j, Y j) ℂ,
    (∀ e y, ‖left e y‖ ≤ (∏ j, (Fintype.card (X j) : ℝ)) * (R * ∏ j, Q j)) ∧
    (∀ y e, ‖right y e‖ ≤ (∏ j, (Fintype.card (X j) : ℝ)) * ((∏ j, I j) * R)) ∧
    (∀ a x y, ‖correction a x y‖ ≤
      (Fintype.card (∀ j, X j) : ℝ)^2 * (∏ j, I j) * R * (∏ j, Q j) + D) ∧
    (∀ a, (correction a).rank ≤ ((corr a).map σ).rank + (
      ((coeff a).map fun t => if t.2.isEmpty then
        Fintype.card (∀ j, Y j) - Fintype.card (∀ j, X j) else 0).sum +
      ((coeff a).map fun t => (t.2.map cost).sum).sum)) ∧
    model = orbitSlice (fun a => main a + correction a) word left right := by
  intro σ base coeff cost main model hm
  refine correctedChain τ g base (fun l j => (U l j).map σ) V coeff word
    (out.map σ) (input.map σ) (fun a => (corr a).map σ) ?_
    b δ R P C loss precision hB hd hp hc h T hT hR ho hi hs hw hcost hprec f r I Q D sel hm
  intro k
  have he := fieldArray_map σ (fun l => fieldProduct (U l)) terms corr word out input k
  simp only [fieldProduct_map] at he
  exact he

end Q484.Upper

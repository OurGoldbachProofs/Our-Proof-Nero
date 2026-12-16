import Q484.Spectral.PathGauge
import Q484.Criterion.PairedModel
import Q484.Readout.GaussianDigit

namespace Q484.Spectral
open Real Q484.Criterion Q484.Readout
open scoped Classical

theorem maskedGauge {Systems Terms Params Entry ι : Type} [Fintype ι] [DecidableEq ι]
    {s d t : ℕ} (digits degree : ℕ)
    (diam base : ℝ) (ha : 0 < diam) (hb : 0 ≤ base)
    (φ : Systems → ((∀ i, siteBasis s d t i) → ℂ) → ℝ) (hn : ∀ b T, 0 ≤ φ b T)
    (position : ChainEntries s d t → Fin t → Entry)
    (entries : Terms → Entry → MvPolynomial (Terms ⊕ Params) ℤ)
    (mask : Params → Option Bool)
    (model : ∀ b k (f : MvPolynomial (Terms ⊕ Params) ℤ →+* ℂ),
      (∀ i c, mask i = some c → f (MvPolynomial.X (Sum.inr i)) = if c then 1 else 0) →
      ∃ M : (Fin s → Fin 2) → ℕ → Matrix ι ι ℂ,
      ∃ R : Matrix ι (EndIndex s d) ℂ, ∃ L : Matrix (EndIndex s d) ι ℂ,
      (∀ y i, f (entries k (position ((groupLegs s d t).symm y) i)) =
        (L * gaugeProduct (M (fun j => y (.inr j) i)) s * R)
          (y (.inl 1) i) (y (.inl 0) i)) ∧
      φ b (chainOutput M R L) ≤ exp (base * log 2 / diam)) :
    ∀ digitsRe digitsIm : Terms ⊕ Params → Fin (2*digits+1) → ℤ,
      (∀ i j, (digitsRe i j).natAbs < 2 ∧ (digitsIm i j).natAbs < 2) →
      (∀ i b, mask i = some b → ∀ y : ℂ, y ≠ 0 →
        radixEval digits (fun i => gaussianDigit digits (digitsRe i) (digitsIm i)) y
          (MvPolynomial.X (Sum.inr i)) = if b then 1 else 0) →
      ∃ p : PairedIndex digits degree Terms → Entry → Polynomial ℂ,
      ∃ e : PairedIndex digits degree Terms → ℕ,
      (∀ k i, (p k i).natDegree ≤ e k) ∧
      (∀ k : Fin (2*digits*degree+1) × Terms, ∀ j, (p (.inl k) j).eval 0 =
        radixEval digits (fun i => gaussianDigit digits (digitsRe i) (digitsIm i))
          (radixNode k.1) (entries k.2 j)) ∧
      (∀ k : Fin (2*digits*degree+1) × Terms, ∀ j, (p (.inr k) j).eval 0 =
        star (radixEval digits (fun i => gaussianDigit digits (digitsRe i) (digitsIm i))
          (radixNode k.1) (entries k.2 j))) ∧
      (∀ b k, ∀ z : ℂ, z ≠ 0 →
        diam * (log (φ b (fun y => ∏ i, (p k (position ((groupLegs s d t).symm y) i)).eval z)) /
          log 2) ≤ base) := by
  intro re im _ fixed
  let f := fun k : Fin (2*digits*degree+1) =>
    radixEval digits (fun i => gaussianDigit digits (re i) (im i)) (radixNode k)
  refine pathGauge_degenerate (ι := ι) diam base ha hb φ hn
    (fun y => position ((groupLegs s d t).symm y))
    (fun k : Fin (2*digits*degree+1) × Terms => fun j => f k.1 (entries k.2 j)) ?_
  intro b k
  cases k with
  | inl k => exact model b k.2 (f k.1) (fun i c h => fixed i c h _ (radixNode_ne k.1))
  | inr k =>
    refine model b k.2 ((starRingEnd ℂ).comp (f k.1)) ?_
    intro i c h
    rw [RingHom.comp_apply]
    have he : f k.1 (MvPolynomial.X (Sum.inr i)) = if c then 1 else 0 :=
      fixed i c h _ (radixNode_ne k.1)
    rw [he]
    cases c <;> simp

end Q484.Spectral

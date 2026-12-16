import Q484.Local.WaveJet
import Q484.Local.ReceivingEval

namespace Q484.Local
open NumberField MvPolynomial Q484.Arch Q484.Tensor
open scoped Classical

variable {P I F V Drow : Type} [Field F] [NumberField F] [AddCommGroup I]

structure RegisterJetInputs (m₀ s₀ : ℕ) (y : ℝ)
    (K : P → Type) [∀ v, NormedField (K v)] [∀ v, Algebra F (K v)]
    (π : P → Equiv.Perm (I × Drow))
    (raw : (Fin (m₀*s₀) × Bool) → ℤ → Matrix (I × Drow) (I × Drow) (MvPolynomial V F))
    (selected : Finset I) (rows : ℕ) (Hrow : ℝ)
    (finBound : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (good : FinitePlace F → I → Prop) (good' : InfinitePlace F → I → Prop)
    (degree : ℕ)
    (original : ∀ v, waveDomain m₀ s₀ y → Matrix (I × Drow) (I × Drow) (K v))
    (x : ∀ v, V → K v) (prec m : ℝ) : Prop where
  hsel : selected.Nonempty
  hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u : waveDomain m₀ s₀ y, ∃ k r d,
    (raw u.1.1 u.1.2 (i,k) (i,r)).coeff d = z) Hrow
  block : ∀ q z (i j : I × Drow), i.1 ≠ j.1 → raw q z i j = 0
  hc : ∀ l x, (selected.filter fun y => ¬ good l (x+y)).card ≤ rows
  hc' : ∀ l x, (selected.filter fun y => ¬ good' l (x+y)).card ≤ rows
  reg : ∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) d i, good l i → ∀ k r,
    l ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ finBound l
  reg' : ∀ (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) d i, good' l i → ∀ k r,
    ‖l.embedding ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l
  hdeg : ∀ (u : waveDomain m₀ s₀ y) i j, (raw u.1.1 u.1.2 i j).totalDegree ≤ degree
  ht0 : ∀ v (u : waveDomain m₀ s₀ y) i j, ‖(original v u -
    ((waveShear (π v) (raw u.1.1 u.1.2)).map (MvPolynomial.map
      (algebraMap F (K v)))).map (eval (x v))) i j‖ ≤ (2 : ℝ) ^ (-40 * prec)
  ho0 : ∀ v (u : waveDomain m₀ s₀ y) i j, ‖original v u i j‖ ≤ (2 : ℝ)^m

set_option maxHeartbeats 1200000 in
theorem registerJet [DecidableEq I] {m₀ s₀ d J : ℕ} (y : ℝ)
    (K : P → Type) [∀ v, NormedField (K v)] [∀ v, Algebra F (K v)]
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ l, k l) ≤ J)
    (π : P → Equiv.Perm (I × ↥S))
    (jet : (Fin (m₀*s₀) × Bool) → ℤ → I → (Fin d → ℕ) → MvPolynomial V F)
    (selected : Finset I) (rows : ℕ) (Hrow : ℝ)
    (finBound : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (good : FinitePlace F → I → Prop) (good' : InfinitePlace F → I → Prop)
    (degree : ℕ)
    (b : ∀ v, waveDomain m₀ s₀ y → I → (Fin d → ℕ) → K v)
    (x : ∀ v, V → K v) (prec m : ℝ)
    (hsel : selected.Nonempty)
    (hc : ∀ l x, (selected.filter fun y => ¬ good l (x+y)).card ≤ rows)
    (hc' : ∀ l x, (selected.filter fun y => ¬ good' l (x+y)).card ≤ rows)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u : waveDomain m₀ s₀ y,
      ∃ k : Fin d → ℕ, (∑ j, k j) ≤ J ∧ ∃ e, (jet u.1.1 u.1.2 i k).coeff e = z) Hrow)
    (hf : ∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) i, good l i →
      ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J → ∀ e,
      l ((jet u.1.1 u.1.2 i k).coeff e) ≤ (2 : ℝ) ^ finBound l)
    (ha : ∀ (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) i, good' l i →
      ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J → ∀ e,
      ‖l.embedding ((jet u.1.1 u.1.2 i k).coeff e)‖ ≤ (2 : ℝ) ^ aa l)
    (hd : ∀ (u : waveDomain m₀ s₀ y) i (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      (jet u.1.1 u.1.2 i k).totalDegree ≤ degree)
    (ht : ∀ v (u : waveDomain m₀ s₀ y) i (k : Fin d → ℕ), (∑ l, k l) ≤ J →
      ‖b v u i k - eval (x v) (MvPolynomial.map (algebraMap F (K v))
        (jet u.1.1 u.1.2 i k))‖ ≤ (2 : ℝ)^(-40 * prec))
    (ho : ∀ v u i (k : Fin d → ℕ), (∑ l, k l) ≤ J → ‖b v u i k‖ ≤ (2 : ℝ)^m) :
    RegisterJetInputs m₀ s₀ y K π (fun q z => polyGridJet S (jet q z))
      selected rows Hrow finBound aa good good' degree
      (fun v u => shiftedJet S (π v) 1 (b v u)) x prec m := by
  obtain ⟨hr,hbl,hf',ha',hd'⟩ :=
    waveJet y S hj jet Hrow finBound aa good good' degree hrow hf ha hd
  obtain ⟨ht0,ho0⟩ := receivingEval K S hj (Equiv.refl _) π
    (fun u : waveDomain m₀ s₀ y => jet u.1.1 u.1.2) b x prec m ht ho
  exact ⟨hsel,hr,hbl,hc,hc',hf',ha',hd',ht0,ho0⟩

end Q484.Local

import Q484.Corners.ProductWeights
import Q484.Corners.AtomVector
import Q484.Corners.AtomScalar

noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Smooth
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000

variable {α β γ L τ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    {N : ℕ} [NeZero N]

theorem local_atom (r : α × (β × γ) → ℤ) (h : (α → γ) → ℂ)
    (Λ : Set ((α → γ) → ZMod N))
    (p : ↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N)
    (l : (α → β) → ↥Λ) :
    let S := allSelections α (β × γ)
    let P := ↥((fullSelectionIndices α (β × γ))ᶜ)
    let F := collapsedFull P (α → β)
    let e := collapsedEquiv P (α → β)
    ∀ (A : ↥F → L → ((τ → ℤ) →+ ℂ)) (B : ↥F → ((τ → ℤ) →+ ℂ))
      (δ : ↥S → ↥F → τ → ℤ) (proper : ↥S → (P ⊕ (α → β)) → ℂ)
      (c : ↥S → ℂ) (t : ↥F → L),
      (∀ a q, proper a (.inl q) = properDelta ℂ a q) →
      (∀ a f, B (e.symm f) (δ a (e.symm f)) = ∑ g, fullDelta ℂ a f g * h g) →
      (∀ a, Complex.exp (c a) = ZMod.stdAddChar (∑ q : P, properDelta (ZMod N) a q * p q)) →
      (∀ a j, Complex.exp (A j (t j) (δ a j)) =
        ZMod.stdAddChar (∑ g, fullDelta (ZMod N) a (e j) g * (l (e j)).val g)) →
      let z := (∑ a, (productWeight r a : ℂ) • atomPhase F A B (δ a) (proper a) (c a)) t
      Complex.exp z.1 = ZMod.stdAddChar (∑ q : ↥S,
        (∏ j ∈ q.val, (r j : ZMod N)) * joinAllowed β Λ p l q) ∧
      phaseLinear z.2 = phase S
        (rowForm (expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β h)))
        (fun i => (r i : ℂ)) := by
  intro S P F e A B δ proper c t hp hz hc ha z
  constructor
  · refine atomScalar_joinAllowed F (productWeight r) A B δ proper c t
      (fun a => ∑ q : P, properDelta (ZMod N) a q * p q)
      (fun a j => ∑ g, fullDelta (ZMod N) a (e j) g * (l (e j)).val g)
      Λ p l e (fun i => (r i : ZMod N)) hc ha ?_ ?_
    · simp only [zsmul_eq_mul, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => by
        rw [← Finset.sum_mul, productWeight_sum_proper]
    · intro j
      simp only [zsmul_eq_mul, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ => by
        rw [← Finset.sum_mul, productWeight_sum_full]
  · refine atom_vector (fun i => (r i : ℂ)) h (productWeight r) (fullDelta ℂ)
      (productWeight_sum_full r ℂ) A B δ proper c t hz ?_
    intro q
    simp only [hp]
    exact productWeight_sum_proper r ℂ q

end Q484.Corners

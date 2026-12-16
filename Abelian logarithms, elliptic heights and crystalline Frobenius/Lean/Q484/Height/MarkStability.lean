import Q484.Height.MarkPolynomial
import Q484.Stopping.Stability

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping Filter MvPolynomial
open scoped Classical

theorem mark_stable_of_counts {I J : Type} [Finite I] [Finite J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (fst snd : J → I) (e n : ℂ) (k : ℕ)
    {α : Type*} (l : Filter α) (W : α → Submodule ℂ (MarkWord I J k → ℂ))
    {G P C : α → Type*} (s : ∀ a, Finset (G a)) (u : ∀ a, Finset (C a))
    (m : α → ℕ) (E : ∀ a, G a → C a → Prop) (R : ∀ a, G a → P a → Prop)
    (tests : ∀ b : MarkIndex I J → ℤ,
      ∀ᶠ a in l, (∃ v ∈ W a, tensorAction k (markMatrix fst snd e n
        (fun i => ((b (.inl (i,0)) : ℂ), (b (.inl (i,1)) : ℂ)))
        (fun j => (b (.inr j) : ℂ))) v ∉ W a) →
        ∃ t : Finset (P a), t.Nonempty ∧
          (∀ i ∈ t, (s a).card ≤ 2 * ((s a).filter (fun g => R a g i)).card) ∧
          (∀ g ∈ s a, t.card ≤ 4 * (t.filter (R a g)).card →
            m a ≤ ((u a).filter (E a g)).card))
    (upper : ∀ᶠ a in l, (u a).Nonempty ∧ ∀ c ∈ u a,
      3 * ((u a).card * ((s a).filter (fun g => E a g c)).card) < (s a).card * m a) :
    ∀ᶠ a in l, ∀ y z, ∀ v ∈ W a, tensorAction k (markMatrix fst snd e n y z) v ∈ W a := by
  have ht := eventual_invariance_of_counts (1 : MvPolynomial (MarkIndex I J) ℂ)
    one_ne_zero (markTensorDegree fst snd e n k) (markTensorEntry fst snd e n k)
    (markTensorEntry_degree fst snd e n k) tensorMatrixUnit l W s u m E R (by
      intro b _
      simpa only [markTensor_expansion] using tests b) upper
  filter_upwards [ht] with a h
  intro y z v hv
  let x : MarkIndex I J → ℂ := Sum.elim (fun p => if p.2 = 0 then (y p.1).1 else (y p.1).2) z
  have hx := h v hv x
  rw [markTensor_expansion] at hx
  simpa [x] using hx

end Q484.Height

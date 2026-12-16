import Q484.Stopping.TensorAction
import Q484.Stopping.Stability
import Q484.Stopping.Space

namespace Q484.Stopping
open MvPolynomial Filter
open scoped Classical

/-- The uniform-in-parameter conclusion applied to the ordered tensor
coordinates of the actual integral equations. -/
theorem eventual_equation_shear {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : Type*} (k : ℕ) (l : Filter α)
    (F : α → Set ((Fin k → Unit ⊕ ι ⊕ (ι × ι)) → ℤ))
    {G I C : α → Type*} (s : ∀ n, Finset (G n)) (u : ∀ n, Finset (C n))
    (m : α → ℕ) (E : ∀ n, G n → C n → Prop)
    (R : ∀ n, G n → I n → Prop)
    (tests : ∀ b : ι → ℤ,
      ∀ᶠ n in l, (∃ v ∈ equationSpace ℂ (F n),
        Q484.Readout.tensorShear k (fun j => (b j : ℂ)) v ∉ equationSpace ℂ (F n)) →
        ∃ t : Finset (I n), t.Nonempty ∧
          (∀ i ∈ t, (s n).card ≤ 2 * ((s n).filter (fun g => R n g i)).card) ∧
          (∀ g ∈ s n, t.card ≤ 4 * (t.filter (R n g)).card →
            m n ≤ ((u n).filter (E n g)).card))
    (upper : ∀ᶠ n in l, (u n).Nonempty ∧ ∀ c ∈ u n,
      3 * ((u n).card * ((s n).filter (fun g => E n g c)).card) < (s n).card * m n) :
    ∀ᶠ n in l, ∀ v ∈ equationSpace ℂ (F n), ∀ x : ι → ℂ,
      Q484.Readout.tensorShear k x v ∈ equationSpace ℂ (F n) := by
  have ht := eventual_invariance_of_counts (1 : MvPolynomial ι ℂ) one_ne_zero
    (tensorDegree ι k) (tensorEntryC k) (tensorEntryC_degree k) tensorMatrixUnit
    l (fun n => equationSpace ℂ (F n)) s u m E R (by
      intro b _
      simpa only [tensorShear_expansion] using tests b) upper
  simpa only [tensorShear_expansion] using ht

end Q484.Stopping

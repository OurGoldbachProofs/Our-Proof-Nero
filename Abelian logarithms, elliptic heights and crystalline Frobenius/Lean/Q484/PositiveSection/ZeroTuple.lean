import Q484.AddChange.Union

namespace Q484.PositiveSection
open Q484.Local Q484.AddChange

theorem zeroTupleEnvelope {X J R F : Type} [Field F] [NumberField F] [Fintype R]
    (coord : X → J → F) {H : ℝ}
    (h : ∀ x, jointEnvelope (fun z => ∃ j, coord x j = z) H) (i : R → X) :
    jointEnvelope (fun z => ∃ r j, coord (i r) j = z) (Fintype.card R * H) := by
  simpa only [Finset.mem_univ, true_and, Finset.card_univ] using
    jointEnvelope_union (family := fun r z => ∃ j, coord (i r) j = z)
      (fun r => h (i r)) Finset.univ

theorem zeroTupleBound {X J R F V : Type} (coord : X → J → F)
    (good : V → X → Prop) (size : V → F → ℝ) (B : V → ℝ)
    (h : ∀ v x, good v x → ∀ j, size v (coord x j) ≤ B v)
    (i : R → X) (v : V) (hi : ∀ r, good v (i r)) :
    ∀ r j, size v (coord (i r) j) ≤ B v :=
  fun r => h v _ (hi r)

end Q484.PositiveSection

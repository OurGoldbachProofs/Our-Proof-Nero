import Q484.FourierCut.FamilyMap
import Q484.JointCrystal.CurveBoxBad
namespace Q484.JointCrystal
open Q484.Readout Q484.Main Q484.FourierCut
open scoped Classical Fin.CommRing
theorem curveBoxUnion {d N : ℕ} [NeZero N] {R : ℝ}
    (perm : Equiv.Perm (Fin d → ZMod N))
    (bad chart : Finset (Fin d → ZMod N)) (keep : (Fin d → ZMod N) → Prop)
    (hb : bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod N))
    (hc : chart.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod N))
    (hk : ∀ x ∉ chart, keep x)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hs : ∀ x ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N x)) Ωᶜ) :
    let omitSet := bad ∪ chart.map perm.toEmbedding
    omitSet.card * ⌊R⌋₊ ^ 40 ≤ 2 * Fintype.card (Fin d → ZMod N) ∧
    (∀ x ∉ omitSet, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N x)) Ωᶜ) ∧
    ∀ x, perm x ∉ omitSet → keep x := by
  intro omitSet
  refine ⟨?_,fun x hx => hs x (fun h => hx (Finset.mem_union_left _ h)),?_⟩
  · apply (Nat.mul_le_mul_right _ (Finset.card_union_le bad (chart.map perm.toEmbedding))).trans
    rw [Finset.card_map, add_mul, two_mul]
    exact Nat.add_le_add hb hc
  · intro x hx
    exact hk x (fun h => hx (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨x,h,rfl⟩)))
end Q484.JointCrystal





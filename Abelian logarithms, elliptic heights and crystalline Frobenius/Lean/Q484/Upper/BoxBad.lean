import Q484.Smooth.GlobalShiftBad
import Q484.FourierCut.GridPhysical
namespace Q484.Upper
open Q484.Smooth Q484.FourierCut Q484.Readout Q484.Main
open scoped Classical Fin.CommRing
noncomputable section
variable {n N : ℕ} [NeZero N]

def boxBad (bad : Finset (FullGrid (Fin n) N)) (p : Equiv.Perm (FullGrid (Fin n) N)) :
    Finset (Multiplicative (FullGrid (Fin n) N)) :=
  bad.map ⟨fun x => Multiplicative.ofAdd (p.symm x),
    fun _ _ h => p.symm.injective (congrArg Multiplicative.toAdd h)⟩

theorem boxBad_iff (bad : Finset (FullGrid (Fin n) N)) (p : Equiv.Perm (FullGrid (Fin n) N))
    (g : Multiplicative (FullGrid (Fin n) N)) :
    g ∈ boxBad bad p ↔ p g.toAdd ∈ bad := by
  constructor
  · intro hg
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hg
    change p (p.symm x) ∈ bad
    rwa [p.apply_symm_apply]
  · intro hg
    exact Finset.mem_map.mpr ⟨_,hg,congrArg Multiplicative.ofAdd (p.symm_apply_apply g.toAdd)⟩

theorem boxBad_budget (bad : Finset (FullGrid (Fin n) N)) (p : Equiv.Perm (FullGrid (Fin n) N))
    {x : ℝ} (hx : 2 ≤ x) (hc : bad.card * ⌊x⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N)) :
    (boxBad bad p).card * ⌈x⌉₊ ^ 8 ≤ Fintype.card (Multiplicative (FullGrid (Fin n) N)) := by
  rw [boxBad, Finset.card_map, Fintype.card_congr (Multiplicative.toAdd : Multiplicative (FullGrid (Fin n) N) ≃ _)]
  exact globalShift_bad_budget hx hc
end
end Q484.Upper


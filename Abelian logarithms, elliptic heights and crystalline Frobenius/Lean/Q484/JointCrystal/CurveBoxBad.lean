import Q484.Smooth.GlobalShiftBad
import Q484.FourierCut.GridPhysical
namespace Q484.JointCrystal
open Q484.Smooth Q484.FourierCut Q484.Readout Q484.Main
open scoped Classical Fin.CommRing
noncomputable section
variable {d N : ℕ} [NeZero N]

def curveBoxBad (bad : Finset (Fin d → ZMod N)) (p : Equiv.Perm (Fin d → ZMod N)) :
    Finset (Multiplicative (Fin d → ZMod N)) :=
  bad.map ⟨fun x => Multiplicative.ofAdd (p.symm x),
    fun _ _ h => p.symm.injective (congrArg Multiplicative.toAdd h)⟩

theorem curveBoxBad_iff (bad : Finset (Fin d → ZMod N)) (p : Equiv.Perm (Fin d → ZMod N))
    (g : Multiplicative (Fin d → ZMod N)) :
    g ∈ curveBoxBad bad p ↔ p g.toAdd ∈ bad := by
  constructor
  · intro hg
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hg
    change p (p.symm x) ∈ bad
    rwa [p.apply_symm_apply]
  · intro hg
    exact Finset.mem_map.mpr ⟨_,hg,congrArg Multiplicative.ofAdd (p.symm_apply_apply g.toAdd)⟩

theorem curveBoxBad_budget (bad : Finset (Fin d → ZMod N)) (p : Equiv.Perm (Fin d → ZMod N))
    {x : ℝ} (hx : 2 ≤ x) (hc : bad.card * ⌊x⌋₊ ^ 40 ≤ 2 * Fintype.card (Fin d → ZMod N)) :
    (curveBoxBad bad p).card * ⌈x⌉₊ ^ 8 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) := by
  rw [curveBoxBad, Finset.card_map, Fintype.card_congr (Multiplicative.toAdd : Multiplicative (Fin d → ZMod N) ≃ _)]
  exact globalShift_bad_budget hx hc
end
end Q484.JointCrystal



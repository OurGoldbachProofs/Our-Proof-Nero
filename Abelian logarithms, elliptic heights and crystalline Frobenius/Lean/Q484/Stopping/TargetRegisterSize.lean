import Q484.Stopping.TargetTowerCardNat
import Q484.Stopping.TargetGridLabels
import Q484.FourierCut.GridShiftPhase
import Q484.Readout.ShiftQ

namespace Q484.Stopping
open Q484.FourierCut Q484.Main Q484.Smooth Q484.Corners Q484.Compression Q484.Scales Q484.Readout Filter
open scoped Classical Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem target_register_size {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let β := Fin ⌈X m^3⌉₊
    let N := m^k
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    let J := m * ⌈smoothR m⌉₊^(k+65)
    let G := Multiplicative (FullGrid (Fin n) N)
    let e := targetWord k (flattenShift n)
    let P₂ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₂ (Fin k → β)
    ∀ [NeZero N] (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N)),
    let P₀ := allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))
    let I := Subtype P₀ × ((RetainedBox F₁ m (jetOrder m) × (Fin k × β → G)) ×
      (Fin k × β → JetIndex d J))
    0 < Fintype.card I ∧ Fintype.card I ≤ 2^(auxU k m/2) := by
  filter_upwards [target_tower_card_nat scale hk (Fintype.card (Fin 1 × Letter (Fin n))),
    scale.m_top.eventually (eventually_ge_atTop 1)] with i bound hm
  intro m β N d J G e P₂ F₁ nz S P₀ I
  have hg : Fintype.card G = N^d := by
    have eq : G ≃ (Fin d → ZMod N) :=
      (shiftQ (flattenShift n) N).toEquiv.trans Multiplicative.ofAdd.symm
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using Fintype.card_congr eq
  refine ⟨Fintype.card_pos_iff.mpr ?_, bound G hg.le P₀⟩
  have hm' : 0 < m := hm
  have hr := smoothR_pos m
  have hJ : 0 < J := Nat.mul_pos hm' (pow_pos (Nat.ceil_pos.mpr hr) _)
  have hL : 0 < jetOrder m := Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast hm') (pow_pos hr 40))
  let j : JetIndex d J := ⟨fun _ => 0, by simpa [jetDegree] using hJ⟩
  let z : JetIndex (F₁ᶜ).card (jetOrder m) := ⟨fun _ => 0, by simpa [jetDegree] using hL⟩
  exact ⟨(targetGridLabels e S β).symm (fun _ => 1, fun _ => 0),
    ((retainedBoxEquiv F₁ m (jetOrder m)).symm (fun _ => ⟨0,hm'⟩, z), fun _ => 1), fun _ => j⟩

end Q484.Stopping
#print axioms Q484.Stopping.target_register_size


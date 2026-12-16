import Q484.Stopping.TargetRegisterSize
import Q484.Stopping.TargetRegisterCount
import Q484.Smooth.GlobalPassive
import Q484.Smooth.MultiJointLift
import Q484.Smooth.OrbitEquiv
namespace Q484.Stopping
open Q484.FourierCut Q484.Main Q484.Smooth Q484.Corners Q484.Compression Q484.Scales Q484.Readout Filter
open scoped Classical Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem target_register_dimensions {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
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
    ∀ {H a : ℕ}
      (row : ((P₂ → ZMod N) × (Fin k × β → JetIndex d J × G)) ×
        JetIndex (F₁ᶜ).card (jetOrder m) ≃ Fin H),
    S.index = m → a = d^k * F₁.card →
    0 < Fintype.card I ∧ Fintype.card I ≤ 2^(auxU k m/2) ∧
    Fintype.card I = H*N^a ∧ H*N^a ≤ 2^(auxU k m/2) := by
  filter_upwards [target_register_size scale hk n] with i size
  intro m β N d J G e P₂ F₁ nz S P₀ I H a row hS ha
  have bounds := size S
  let rows := multiJointRows (RetainedBox F₁ m (jetOrder m)) (Fin k × β) G d J
  let orb := orbitEquiv F₁ m (jetOrder m) (Multiplicative S)
  let E₀ := ((Equiv.refl (Subtype P₀)).prodCongr rows).trans
    (globalPassiveRow (targetGridLabels e S β) orb row)
  exact ⟨bounds.1, bounds.2, target_register_count (U := auxU k m) F₁ S E₀ hS ha bounds.2⟩
end Q484.Stopping
#print axioms Q484.Stopping.target_register_dimensions

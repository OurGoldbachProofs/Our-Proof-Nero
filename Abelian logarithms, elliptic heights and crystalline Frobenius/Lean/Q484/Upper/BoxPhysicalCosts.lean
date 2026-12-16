import Q484.Compression.PhysicalBoxPacking
import Q484.Compression.PhysicalCard
import Q484.Upper.BoxPhysicalCharge
import Q484.Readout.ShiftQ
import Q484.Stopping.TargetSample

namespace Q484.Upper
open Q484.Main Q484.Scales Q484.Criterion Q484.Smooth Q484.Corners Q484.Readout Q484.Stopping Q484.Compression Q484.Tensor Real Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem boxPhysicalCosts {seq deg : ℕ → ℕ} (h : PaperScale seq deg)
    {k n d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (e : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n)) :
    ∀ᶠ i in atTop,
      let M := seq i
      let N := M^k
      let β := Fin ⌈X M^3⌉₊
      let slots := k*(⌈X M^3⌉₊*d)
      let stage := auxU k M
      let y := gridY M
      let V₀ := stage*((waveIndices y).card+1)
      let J₀ := M*⌈smoothR M⌉₊^(k+65)
      let P₂ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
      let full := collapsedFull P₂ (Fin k → β)
      let total := d^k*full.card
      let G := Multiplicative (FullGrid (Fin n) N)
      ∀ [NeZero N] [Nonempty β]
        (S₀ : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N)), S₀.index = M →
        (Fin slots ≃ Fin k × β × Fin d) →
      let P₀ := allowedLabels β (S₀.map (targetEquiv N (targetWord k e)).toAddMonoidHom : Set ((Fin k → Fin d) → ZMod N))
      let W₀ := (Fin k × β → JetIndex d J₀)
      let X₀ := Subtype P₀ × ((RetainedBox full M (jetOrder M) × (Fin k × β → G)) × W₀)
      let Y := JetIndex (fullᶜ).card (jetOrder M) × (((P₂ → ZMod N) × W₀) × (Fin slots → Fin N))
      let H := Fintype.card Y
      let T := log (Fintype.card (sliceData H total N (gridS k M))) + log H + 1 + 7*log 2 + 600*log stage
      let r := ⌈exp T⌉₊
      let a := uniformActive (N^total) r V₀
      0 < Fintype.card X₀ → Fintype.card X₀ ≤ 2^(stage/2) →
      0 < r ∧ k*(3*2^k) ≤ stage ∧ (r:ℝ) ≤ 2*exp T ∧
      exp T ≤ (deg i:ℝ)^(((1/2:ℝ)/4)*full.card) ∧ r*V₀^1000 ≤ N^total ∧
      Fintype.card X₀ = N^total*H ∧ a*r*H ≤ 2^stage ∧
      (((waveIndices y).card*(k*(3*2^k))*(8*stage^500) : ℕ):ℝ) ≤ smoothR M^3 := by
  filter_upwards [physical_box_packing h hk hd, boxPhysicalCharge h (show 0 < k by omega)] with i pack charge
  intro M N β slots stage y V₀ J₀ P₂ full total G nz nb S₀ hs idx P₀ W₀ X₀ Y H T r a hx hx₀
  have hc : Fintype.card X₀ = N^total*H :=
    physical_card β W₀ (targetWord k e) S₀ hs idx (shiftQ e N).toEquiv (jetOrder M) rfl
  have hH : 0 < H := Nat.pos_of_ne_zero fun hh => by rw [hc, hh, mul_zero] at hx; omega
  have hbound : N^total*H ≤ 2^(stage/2) := hc.symm.le.trans hx₀
  obtain ⟨hr,hrT,hT,hvol,hsize⟩ := pack hH hbound
  exact ⟨hr,charge.1,hrT,hT,hvol,hc,hsize,charge.2⟩
end Q484.Upper



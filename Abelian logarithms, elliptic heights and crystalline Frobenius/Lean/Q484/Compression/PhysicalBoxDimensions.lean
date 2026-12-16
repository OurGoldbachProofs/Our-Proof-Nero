import Q484.Upper.BoxPhysicalCosts
import Q484.Compression.PhysicalRegisterSize
import Q484.Compression.PhysicalWordDimensions

namespace Q484.Criterion
open Q484.Upper Q484.Main Q484.Scales Q484.Criterion Q484.Smooth Q484.Corners Q484.Readout Q484.Stopping Q484.Compression Q484.Tensor Real Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem physical_box_dimensions {seq deg : ℕ → ℕ} (h : PaperScale seq deg)
    {k n d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (e : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n)) :
    ∀ᶠ i in atTop,
      let M := seq i
      let N := M^k
      let β := Fin ⌈X M^3⌉₊
      let slots := k*(⌈X M^3⌉₊*d)
      let stage := auxU k M
      let y := gridY M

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

      PhysicalWordDimensions X₀ Y total N (gridS k M) stage y := by
  filter_upwards [physical_word_dimensions h hk hd, boxPhysicalCosts h hk hd e,
    target_register_size_generic h hk e] with i dims cost size
  intro M N β slots stage y J₀ P₂ full total G nz nb S₀ hs idx P₀ W₀ X₀ Y
  obtain ⟨hx,hx₀⟩ := size S₀
  obtain ⟨_,_,_,_,hvol,hcard,_⟩ := cost S₀ hs idx hx hx₀
  have hf : full.card = ⌈X M^3⌉₊^k := by
    simp only [full, collapsedFull, Finset.card_map, Finset.card_univ, Fintype.card_fun, β, Fintype.card_fin]
  exact dims X₀ Y total (congrArg (fun n => d^k*n) hf) hx hx₀ hcard hvol

end Q484.Criterion



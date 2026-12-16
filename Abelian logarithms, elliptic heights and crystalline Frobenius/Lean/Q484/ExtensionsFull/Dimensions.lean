import Q484.Compression.PhysicalBoxDimensions

namespace Q484.ExtensionsFull
open Q484.Upper Q484.Main Q484.Scales Q484.Criterion Q484.Smooth Q484.Corners Q484.Readout Q484.Stopping Q484.Compression Q484.Tensor Q484.Spectral Real Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

/-- The packed repetition and block dimensions use the same correction width
as the original station budget, chosen at its lower endpoint. -/
def PackedWidths (a r H steps D U : ℕ) : Prop :=
  let width := ⌊(a:ℝ)*r*H*((U:ℝ)^500)⁻¹⌋₊
  ∃ (factor : ℕ) (c h : ℝ),
    0 < factor ∧ a*r*H + width ≤ 2^(2*U) ∧
    0 ≤ c ∧ 0 ≤ h ∧ c ≤ (U:ℝ) ∧
    c + h ≤ (steps:ℝ) + log D / log 2 + ((U:ℝ)^100)⁻¹ ∧
    1 ≤ (steps:ℝ) - 2*h ∧
    (factor:ℝ)*r ≤ exp (c * log 2) ∧
    (packingBound a factor steps:ℝ)*H ≤ exp (h * log 2) ∧
    (width:ℝ) ≤ ((factor:ℝ)*r) * ((packingBound a factor steps:ℝ)*H) *
      ((U:ℝ)^500)⁻¹

theorem packedWidths_of_sizes {r total N s U : ℕ} {I Core : Type}
    [Fintype I] [Fintype Core] {y : ℝ}
    (sizes : PhysicalWordSizes r I Core total N s U y) :
    PackedWidths (uniformActive (N^total) r (U*((waveIndices y).card+1))) r
      (Fintype.card Core) (total*s) (Fintype.card (sliceData (Fintype.card Core) total N s)) U := by
  obtain ⟨_,_,_,_,_,_,_,width,factor,c,h,_,hcard,hpos,hlo,hc,hh,hcu,hvol,hgap,
    hrep,hcore,hrank⟩ := sizes
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hcard hlo hrep hcore hrank
  rw [← Nat.mul_assoc] at hcard
  exact ⟨factor,c,h,hpos,(Nat.add_le_add_left hlo _).trans hcard,hc,hh,hcu,hvol,hgap,
    hrep,hcore,(Nat.cast_le.mpr hlo).trans hrank⟩

theorem boxDimensions {seq deg : ℕ → ℕ} (h : PaperScale seq deg)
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
      PhysicalWordDimensions X₀ Y total N (gridS k M) stage y ∧
      0 < r ∧ r*V₀^1000 ≤ N^total ∧ Fintype.card X₀ = N^total*H ∧ a*r*H ≤ 2^stage ∧
      PackedWidths a r H (total*gridS k M) (Fintype.card (sliceData H total N (gridS k M))) stage := by
  filter_upwards [physical_box_dimensions h hk hd e, boxPhysicalCosts h hk hd e,
    target_register_size_generic h hk e] with i dims cost size
  intro M N β slots stage y V₀ J₀ P₂ full total G nz nb S₀ hs idx P₀ W₀ X₀ Y H T r a
  obtain ⟨hx,hx₀⟩ := size S₀
  obtain ⟨hr,_,_,_,hvol,hcard,hsize,_⟩ := cost S₀ hs idx hx hx₀
  have hdims := dims S₀ hs idx
  exact ⟨hdims,hr,hvol,hcard,hsize,packedWidths_of_sizes (r := r) (I := X₀) (Core := Y)
    (total := total) (N := N) (s := gridS k M) (U := stage) (y := y) hdims⟩

end Q484.ExtensionsFull

import Q484.TraceNext.DimensionPaper
import Q484.Compression.PhysicalCard
import Q484.MovingCompare.OrbitRegisterCard

namespace Q484.TraceNext
open Q484.Tensor Q484.Smooth Q484.Scales Q484.Stopping Q484.Compression
open Q484.MovingCompare Q484.Upper Q484.Corners Real Filter
open scoped Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192

theorem outer_dimensions {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ∀ᶠ i in atTop,
    let m := seq i
    let B := ⌈(X m)^3⌉₊
    let N := m^k
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ) * smoothR m ^ 20⌉₊
    let α := Fin k
    let β := Fin B
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let total := d^k*F₁.card
    let slots := k*(B*d)
    ∀ [NeZero N] [Nonempty β] {G : Type} [Fintype G]
      (S : AddSubgroup ((α → Fin d) → ZMod N))
      (qG : α × β → G → Fin d → ZMod N),
    S.index = m → (∀ r, Function.Bijective (qG r)) →
    let W₀ := (α × β → JetIndex d J₀)
    let I₁ := (Fin slots → Fin N)
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let X := Y₁ × ((T₁ × (α × β → G)) × W₀)
    let H₀ := Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × I₁))
    0 < H₀ ∧
    Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × I₁)) = H₀ ∧
    1 ≤ (F₁.card:ℝ) ∧ total ≤ auxU k m ∧
    log (H₀:ℝ) ≤ (F₁.card:ℝ) * (passiveBeta k d * log (smoothR m)) ∧
    Fintype.card X = H₀*N^total := by
  filter_upwards [paper_box_register_dimensions scale hk hd,
    scale.m_top.eventually (eventually_gt_atTop 0)] with i regs hm
  intro m B N J₀ J α β P₁ F₁ total slots nz nb G fg S qG hs hq W₀ I₁ Y₁ T₁ X H₀
  have hr := smoothR_pos m
  have hm' : 0 < m := hm
  have hJ : 0 < J := Nat.ceil_pos.mpr (by positivity)
  have hJ₀ : 0 < J₀ := Nat.ceil_pos.mpr (by positivity)
  have hH : 0 < H₀ := by
    letI := orbit_jet_nonempty d hJ₀
    letI := orbit_jet_nonempty (F₁ᶜ).card hJ
    unfold H₀ W₀ I₁
    exact Fintype.card_pos
  obtain ⟨hn,hu,hl⟩ := regs hH
  refine ⟨hH,rfl,hn,hu,hl,?_⟩
  let r : α × β := (⟨0,by omega⟩, Classical.choice nb)
  let g := (Equiv.ofBijective (qG r) (hq r)).trans
    (Multiplicative.ofAdd : (Fin d → ZMod N) ≃ _)
  let idx : Fin slots ≃ Fin k × Fin B × Fin d := Fintype.equivOfCardEq
    (by simp only [Fintype.card_prod, Fintype.card_fin, slots])
  let e := Equiv.refl (Fin k → Fin d)
  have he : S.map (targetEquiv N e).toAddMonoidHom = S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · exact fun hx => ⟨x,hx,rfl⟩
  have hc := physical_card (Fin B) W₀ (total := total) e S hs idx g J rfl
  rw [he] at hc
  rw [Nat.mul_comm H₀]
  exact hc

#print axioms outer_dimensions
end Q484.TraceNext

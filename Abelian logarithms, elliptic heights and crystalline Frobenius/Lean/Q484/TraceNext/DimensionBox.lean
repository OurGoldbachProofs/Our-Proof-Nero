import Q484.TraceNext.DimensionActual
import Q484.TraceNext.DimensionCore
import Q484.Compression.PhysicalBoxPacking

namespace Q484.TraceNext
open Q484.Tensor Q484.Smooth Q484.Scales Q484.Stopping Q484.Compression
open Q484.MovingCompare Q484.Upper Real Filter Asymptotics
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192

noncomputable def passiveBeta (k d : ℕ) : ℝ :=
  let c := k*(Fintype.card (Fin d)+1)^k + (2*d)*k + k*k*Fintype.card (Fin d)
  (k:ℝ)*k + 3*c*2^k

theorem box_register_dimensions {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
      ∀ᶠ i in atTop,
      let m := seq i
      let B := ⌈(X m)^3⌉₊
      let N := m^k
      let J₀ := m * ⌈smoothR m⌉₊^(k+65)
      let P := ↥((fullSelectionIndices (Fin k) (Fin B × Fin d))ᶜ)
      let full := collapsedFull P (Fin k → Fin B)
      let total := d^k*full.card
      let slots := k*(B*d)
      ∀ [NeZero N] [Nonempty (Fin B)],
      let W₀ := (Fin k × Fin B → JetIndex d J₀)
      let Y := JetIndex (fullᶜ).card (jetOrder m) × (((P → ZMod N) × W₀) × (Fin slots → Fin N))
      let H := Fintype.card Y
      0 < H → 1 ≤ (full.card:ℝ) ∧ total ≤ auxU k m ∧
        log (H:ℝ) ≤ (full.card:ℝ) * (passiveBeta k d * log (smoothR m)) := by
  let c := k*(Fintype.card (Fin d)+1)^k + (2*d)*k + k*k*Fintype.card (Fin d)
  have hk' : 0 < k := by omega
  have hb : 0 < d^k := by positivity
  filter_upwards [passive_dimension scale hk' c,
    physical_jet_budget scale (d := d) (c := c) (Fin d) hk le_rfl,
    node_coordinates scale hk' hb (a := 1) (C := 1) (E := 1) (T₀ := 3)
      zero_lt_one le_rfl (by norm_num) le_rfl] with i core budget coords
  intro m B N J₀ P full total slots nz nb W₀ Y H hH
  let W₃ := (P → ZMod N) × W₀
  let W₂ := (P → ZMod N) × (W₀ × (Fin (slots-k) → Fin N))
  have hB : 0 < B := by simpa only [Fintype.card_fin] using (Fintype.card_pos (α := Fin B))
  have hslots : k ≤ slots := Nat.le_mul_of_pos_right _ (Nat.mul_pos hB hd)
  have hwidth : Fintype.card W₃ * N^slots = Fintype.card W₂ * N^k :=
    orbit_register_width hslots N (P → ZMod N) W₀
  have hwidth' : Fintype.card W₃ * N^(k*(B*Fintype.card (Fin d))) = Fintype.card W₂ * N^k :=
    by rw [Fintype.card_fin]; exact hwidth
  obtain ⟨hf,hjet,hW⟩ := budget (W₂ := W₂) (W₃ := W₃) rfl hwidth'
  change full.card = B^k at hf
  have ht₀ : (fullᶜ).card ≤ c*((1+B)^k-full.card) := by simpa only [Finset.card_compl] using hjet
  change Fintype.card W₂ ≤ m^(c*((1+B)^k-full.card)) at hW
  rw [hf] at ht₀ hW
  have idx : ((Fin k → Fin N) × (W₂ × JetIndex (fullᶜ).card (jetOrder m))) ≃ Fin H := by
    apply Fintype.equivFinOfCardEq
    change Fintype.card _ = Fintype.card (JetIndex (fullᶜ).card (jetOrder m) ×
      (W₃ × (Fin slots → Fin N)))
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hwidth]
    ring
  have hpass := core idx ht₀ hW hH
  obtain ⟨_,_,_,_,hs,hpos,_⟩ := coords
  let s := gridS k m
  change d^k*B^k*s+1 ≤ auxU k m at hs
  change 0 < d^k*B^k*s at hpos
  have hs0 : 0 < s := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hpos; omega)
  have hn : d^k*B^k ≤ auxU k m :=
    (Nat.le_mul_of_pos_right _ hs0).trans (Nat.le_of_succ_le hs)
  unfold total
  rw [hf]
  exact ⟨by exact_mod_cast (show 1 ≤ B^k from pow_pos hB k),hn,hpass⟩

/-- The passive registers and number of selections are those of the
actual rectangular chain. Neither a packed width nor a gap is an input. -/
theorem rectangular_box_dimensions {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) {η : ℝ} (hη : 0 < η) :
    let U := fun i => (auxU k (seq i) : ℝ)
    ∃ δ g : ℕ → ℝ,
      (∀ c : ℝ, 0 < c → δ =o[atTop] (fun i => U i ^ (-c))) ∧
      Tendsto g atTop atTop ∧
      ∀ᶠ i in atTop,
      let m := seq i
      let B := ⌈(X m)^3⌉₊
      let N := m^k
      let s := gridS k m
      let J₀ := m * ⌈smoothR m⌉₊^(k+65)
      let P := ↥((fullSelectionIndices (Fin k) (Fin B × Fin d))ᶜ)
      let full := collapsedFull P (Fin k → Fin B)
      let total := d^k*full.card
      let slots := k*(B*d)
      ∀ [NeZero N] [Nonempty (Fin B)],
      let W₀ := (Fin k × Fin B → JetIndex d J₀)
      let Y := JetIndex (fullᶜ).card (jetOrder m) × (((P → ZMod N) × W₀) × (Fin slots → Fin N))
      let H := Fintype.card Y
      let D := Fintype.card (sliceData H total N s)
      ∀ {w : ℕ} (x : Fin w → Fin (d^k) → ℤ) {t volume : ℝ},
      0 < H → 0 < w → w ≤ d^k → (∀ j, x j ≠ 0) → 0 ≤ t → 0 < volume →
      (deg i : ℝ) ^ (η + t * (w:ℝ)) * (∏ j, ‖x j‖) ≤ volume →
      let Q := ((∏ j, sideMultiplier (fun l => ‖x l‖) (deg i : ℝ) t η j : ℕ) : ℝ)
      let A := ((N:ℝ)^(d^k) * Q / volume)^full.card
      let I := (⌈volume / Q⌉₊ : ℝ)^full.card
      logb 2 (A * I * H) ≤ ((total*s:ℕ):ℝ) + logb 2 D + δ i ∧
      g i ≤ (((total*s:ℕ):ℝ) - logb 2 A - 2 * logb 2 H) / logb 2 (U i) := by
  intro U
  obtain ⟨δ,g,hδ,hg,hall⟩ := actual_rectangular_dimensions scale (by omega : 0 < k) hη (d^k)
    (passiveBeta k d)
  refine ⟨δ,g,hδ,hg,?_⟩
  filter_upwards [hall, box_register_dimensions scale hk hd] with i dim regs
  intro m B N s J₀ P full total slots nz nb W₀ Y H D w x t volume hH hw hwb hx ht hv hcost
  obtain ⟨hn,hcap,hpass⟩ := regs hH
  exact dim x hw hwb hx ht hv hcost hn (Nat.cast_le.mpr hcap) hH hpass

end Q484.TraceNext

import Q484.TraceNext.DimensionBox

namespace Q484.TraceNext
open Q484.Tensor Q484.Smooth Q484.Scales Q484.Stopping Q484.Compression
open Q484.MovingCompare Q484.Upper Real Filter
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192

def jet_order_embedding (d : ℕ) {a b : ℕ} (h : a ≤ b) : JetIndex d a ↪ JetIndex d b where
  toFun x := ⟨x.val, x.property.trans_le h⟩
  inj' := fun _ _ e => Subtype.ext (congrArg (fun z : JetIndex d b => z.val) e)

theorem paper_jet_orders (m k : ℕ) (hr : 1 ≤ smoothR m) :
    ⌈(m:ℝ) * smoothR m ^ 20⌉₊ ≤ jetOrder m ∧
    jetOrder m ≤ m * ⌈smoothR m⌉₊^(k+65) := by
  unfold jetOrder
  constructor
  · exact Nat.ceil_mono (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr (by decide : 20 ≤ 40)) (Nat.cast_nonneg m))
  · apply Nat.ceil_le.mpr
    rw [Nat.cast_mul, Nat.cast_pow]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
    exact (pow_le_pow_right₀ hr (by omega : 40 ≤ k+65)).trans
      (pow_le_pow_left₀ (smoothR_pos m).le (Nat.le_ceil _) _)

/-- Proper variables have total degree below ceil(m R^20), and each
individual register has degree below ceil(m R^40). -/
theorem paper_box_register_dimensions {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
      ∀ᶠ i in atTop,
      let m := seq i
      let B := ⌈(X m)^3⌉₊
      let N := m^k
      let J₀ := jetOrder m
      let J' := ⌈(m:ℝ) * smoothR m ^ 20⌉₊
      let P := ↥((fullSelectionIndices (Fin k) (Fin B × Fin d))ᶜ)
      let full := collapsedFull P (Fin k → Fin B)
      let total := d^k*full.card
      let slots := k*(B*d)
      ∀ [NeZero N] [Nonempty (Fin B)],
      let W₀ := (Fin k × Fin B → JetIndex d J₀)
      let Y := JetIndex (fullᶜ).card J' × (((P → ZMod N) × W₀) × (Fin slots → Fin N))
      let H := Fintype.card Y
      0 < H → 1 ≤ (full.card:ℝ) ∧ total ≤ auxU k m ∧
        log (H:ℝ) ≤ (full.card:ℝ) * (passiveBeta k d * log (smoothR m)) := by
  filter_upwards [box_register_dimensions scale hk hd,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i regs hr
  intro m B N J₀ J' P full total slots nz nb W₀ Y H hH
  obtain ⟨hp,hj⟩ := paper_jet_orders m k hr
  let Y₁ := JetIndex (fullᶜ).card (jetOrder m) × (((P → ZMod N) ×
    (Fin k × Fin B → JetIndex d (m * ⌈smoothR m⌉₊^(k+65)))) × (Fin slots → Fin N))
  have hcard : H ≤ Fintype.card Y₁ := by
    unfold H Y Y₁ W₀
    simp only [Fintype.card_prod, Fintype.card_fun]
    exact Nat.mul_le_mul (Fintype.card_le_of_embedding (jet_order_embedding _ hp))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Fintype.card_le_of_embedding (jet_order_embedding d hj)) _)))
  obtain ⟨hn,hu,hl⟩ := regs (hH.trans_le hcard)
  exact ⟨hn,hu,(Real.log_le_log (Nat.cast_pos.mpr hH) (Nat.cast_le.mpr hcard)).trans hl⟩

#print axioms paper_box_register_dimensions
end Q484.TraceNext

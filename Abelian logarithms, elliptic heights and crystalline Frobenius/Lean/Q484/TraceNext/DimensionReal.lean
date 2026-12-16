import Q484.TraceNext.RealGridShape
import Q484.TraceNext.DimensionBox
import Q484.Tensor.CoordinateCards

namespace Q484.TraceNext
open Q484.Tensor Q484.Smooth Q484.Scales Q484.Stopping Q484.Compression
open Q484.MovingCompare Q484.Upper Q484.Readout Real Filter Asymptotics Q484.TraceFull
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192

private theorem real_tile_rows_ceil (v Q : ℕ) (hq : 0 < Q) : tileRows v Q = ⌈(v:ℝ)/Q⌉₊ := by
  have hp : 0 < (Q:ℝ) := Nat.cast_pos.mpr hq
  apply le_antisymm
  · by_contra! h
    have ht := tileRows_minimal v Q _ h
    have hu := (div_le_iff₀ hp).mp (Nat.le_ceil ((v:ℝ)/Q))
    exact (not_lt.mpr hu) (by exact_mod_cast ht)
  · exact Nat.ceil_le.mpr ((div_le_iff₀ hp).mpr (by exact_mod_cast tileRows_cover v Q hq))

/-- The three indices are exactly the ones used in localChain. -/
theorem real_local_grid_shape {σ D W : Type} [Fintype σ] [DecidableEq σ]
    [Fintype D] [Fintype W] {b level k H w d₀ N J : ℕ} {deg : ℝ} [NeZero N]
    (full : Finset σ) (q : Fin w → ℕ) [∀ j, NeZero (N * q j)]
    (x : Fin w → Fin b → ℤ) {t η β : ℝ}
    (hN : N = level ^ k) (hH : 0 < H) (hw : 0 < w) (hwb : w ≤ b)
    (hx : ∀ j, x j ≠ 0) (ht : 0 ≤ t) (hd : 0 < d₀)
    (budget : deg ^ (η + t * (w:ℝ)) * (∏ j, ‖x j‖) ≤ d₀)
    (hq : q = sideMultiplier (fun l => ‖x l‖) deg t η)
    (hc : Fintype.card D * N^w * d₀ = N^b)
    (hcore : Fintype.card (JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) = H)
    (hn : 1 ≤ (full.card:ℝ)) (hu : b*full.card ≤ auxU k level)
    (hl : log (H:ℝ) ≤ (full.card:ℝ) * (β * log (smoothR level))) :
    RealGridShape b level deg k H (b*full.card) N (gridS k level)
      (Fintype.card ((↥full → AddChar (faceBox (fun j => N * q j)) ℂ) × (↥full → D)))
      (Fintype.card (↥full → Fin (tileRows d₀ (∏ j, q j))))
      (Fintype.card (JetIndex (fullᶜ).card J × (W × (Fin k → Fin N)))) η β := by
  have hp : 0 < N := NeZero.pos _
  have hq' : 0 < ∏ j, q j := Finset.prod_pos fun j _ =>
    Nat.pos_of_ne_zero (fun he => NeZero.ne (N * q j) (by rw [he, mul_zero]))
  have hd' : 0 < Fintype.card D := Nat.pos_of_ne_zero fun he => by
    rw [he,zero_mul,zero_mul] at hc
    exact (pow_ne_zero b hp.ne') hc.symm
  have hi : 0 < tileRows d₀ (∏ j, q j) := Nat.pos_of_ne_zero fun he => by
    have h := tileRows_cover d₀ _ hq'
    rw [he,zero_mul] at h
    omega
  rw [Fintype.card_prod, coordinate_card_A, coordinate_card_I, Fintype.card_fun, Fintype.card_coe]
  refine ⟨hH,by positivity,by positivity,hcore,hN,rfl,full.card,w,x,t,(d₀:ℝ),
    hw,hwb,hx,ht,Nat.cast_pos.mpr hd,budget,rfl,hn,hu,hl,?_⟩
  dsimp only
  rw [← hq, real_tile_rows_ceil _ _ hq']
  constructor
  · rw [Nat.cast_pow]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [← mul_pow]
  refine congrArg (fun z : ℝ => z ^ full.card) ?_
  apply (eq_div_iff (by positivity : (d₀:ℝ) ≠ 0)).mpr
  have hx' : (Fintype.card D:ℝ) * (N:ℝ)^w * d₀ = (N:ℝ)^b := by exact_mod_cast hc
  rw [← hx']
  ring

theorem real_box_grid_shape {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (η : ℝ) :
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
      let W₂ := (P → ZMod N) × (W₀ × (Fin (slots-k) → Fin N))
      ∀ {w d₀ : ℕ} {D : Type} [Fintype D] (q : Fin w → ℕ) [∀ j, NeZero (N*q j)]
        (x : Fin w → Fin (d^k) → ℤ) {t : ℝ},
      0 < H → 0 < w → w ≤ d^k → (∀ j, x j ≠ 0) → 0 ≤ t → 0 < d₀ →
      (deg i) ^ (η + t * (w:ℝ)) * (∏ j, ‖x j‖) ≤ d₀ →
      q = sideMultiplier (fun l => ‖x l‖) (deg i) t η →
      Fintype.card D * N^w * d₀ = N^(d^k) →
      RealGridShape (d^k) m (deg i) k H total N (gridS k m)
        (Fintype.card ((↥full → AddChar (faceBox (fun j => N * q j)) ℂ) × (↥full → D)))
        (Fintype.card (↥full → Fin (tileRows d₀ (∏ j, q j))))
        (Fintype.card (JetIndex (fullᶜ).card (jetOrder m) × (W₂ × (Fin k → Fin N)))) η
        (passiveBeta k d) := by
  filter_upwards [box_register_dimensions (floor_scale hm hdg hr hlg) hk hd] with i regs
  intro m B N J₀ P full total slots nz nb W₀ Y H W₂ w d₀ D fD q nq x t hH hw hwb hx ht hv budget hq hc
  obtain ⟨hn,hu,hl⟩ := regs hH
  refine real_local_grid_shape (D := D) (W := W₂) (J := jetOrder m) (N := N)
    full q x rfl hH hw hwb hx ht hv budget hq hc ?_ hn hu hl
  let W₃ := (P → ZMod N) × W₀
  have hB : 0 < B := by simpa only [Fintype.card_fin] using (Fintype.card_pos (α := Fin B))
  have hslots : k ≤ slots := Nat.le_mul_of_pos_right _ (Nat.mul_pos hB hd)
  have hwidth : Fintype.card W₃ * N^slots = Fintype.card W₂ * N^k :=
    orbit_register_width hslots N (P → ZMod N) W₀
  change Fintype.card (JetIndex (fullᶜ).card (jetOrder m) × (W₂ × (Fin k → Fin N))) =
    Fintype.card (JetIndex (fullᶜ).card (jetOrder m) × (W₃ × (Fin slots → Fin N)))
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hwidth]

#print axioms real_box_grid_shape
end Q484.TraceNext

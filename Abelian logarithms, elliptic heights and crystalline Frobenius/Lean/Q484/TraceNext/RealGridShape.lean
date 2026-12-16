import Q484.TraceNext.DimensionGrid
import Q484.TraceNext.Dimension
import Q484.TraceFull.FloorScale

namespace Q484.TraceNext
open Q484.Tensor Q484.Scales Q484.Smooth Q484.TraceFull Real Filter Asymptotics
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

/-- Lines 713–735. The excess and the lower bound on the normalized gap
are independent of the node, rank of the lattice, and chosen basis.
The original state and register bounds use natural logs. -/
theorem real_uniform_rectangular_dimensions {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) (b : ℕ) (C : ℝ)
    (error : ℕ → ℝ)
    (he : ∀ c : ℝ, 0 < c → error =o[atTop] (fun i => (auxU k (M i) : ℝ)^(-c))) :
    let U := fun i => (auxU k (M i) : ℝ)
    ∃ δ g : ℕ → ℝ,
      (∀ c : ℝ, 0 < c → δ =o[atTop] (fun i => U i ^ (-c))) ∧
      Tendsto g atTop atTop ∧
      ∀ᶠ i in atTop, ∀ {w n : ℕ} (x : Fin w → Fin b → ℤ) {t volume A H d s original : ℝ},
        0 < w → w ≤ b → (∀ j, x j ≠ 0) → 0 ≤ t → 0 < volume →
        (D i) ^ (η + t * (w:ℝ)) * (∏ j, ‖x j‖) ≤ volume →
        1 ≤ (n:ℝ) → (n:ℝ) ≤ U i → 0 < A → 0 < H → 0 < original →
        log original ≤ s * log 2 + log d + error i →
        log d + log H + error i ≤ (n:ℝ) * (C * log (smoothR (M i))) →
        let Q := ((∏ j, sideMultiplier (fun l => ‖x l‖) (D i) t η j : ℕ) : ℝ)
        let I := (⌈volume / Q⌉₊ : ℝ)^n
        A * I * H ≤ original * (((⌈volume / Q⌉₊ : ℝ) * Q) / volume)^n →
        logb 2 (A * I * H) ≤ s + logb 2 d + δ i ∧
        g i ≤ (s - logb 2 A - 2 * logb 2 H) / logb 2 (U i) := by
  intro U
  have h := floor_scale hm hd hr hl
  let G := fun i => η / 2 * log (⌊D i⌋₊ : ℝ) - b
  obtain ⟨hpad,hg,hs⟩ := dimension_scales h hk hη b C
  refine ⟨fun i => (log 2)⁻¹ * (error i + U i * exp (-G i)),
    fun i => (G i / 2) / log (U i),
    fun c hc => ((he c hc).add (hpad c)).const_mul_left _, hg, ?_⟩
  have hu : Tendsto U atTop atTop := tendsto_natCast_atTop_atTop.comp ((U_top hk).comp h.m_top)
  filter_upwards [hs, hu.eventually (eventually_gt_atTop 1),
    floor_compare hd] with i hs' hu' hfloor
  intro w n x t volume A H d s original hw hwb hx ht hv budget hn hnU ha hh ho hsize haux Q I hcount
  have hd' : 1 ≤ D i := hfloor.1.trans hfloor.2.1
  obtain ⟨hrep,hq,hQ⟩ := gain_rectangle x n hw hx hd' ht hη.le hv budget
  have hgap : G i ≤ η / 2 * log (D i) - w :=
    sub_le_sub (mul_le_mul_of_nonneg_left
      (Real.log_le_log (zero_lt_one.trans_le hfloor.1) hfloor.2.1) (by positivity))
      (Nat.cast_le.mpr hwb)
  have hi : 0 < I := pow_pos (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (div_pos hv hq))) _
  obtain ⟨hvol,hsave⟩ := rectangle_dimension ha hi hh ho hq hv hn hnU hs'.2
    (hQ.trans (neg_le_neg hgap)) hsize hcount
    ((mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n)).trans hrep)
    (haux.trans (mul_le_mul_of_nonneg_left hs'.1 (Nat.cast_nonneg n)))
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  constructor
  · unfold logb
    refine (div_le_div_of_nonneg_right hvol h₂.le).trans ?_
    rw [add_div, add_div, mul_div_cancel_right₀ _ h₂.ne', inv_mul_eq_div]
  · unfold logb
    refine (div_le_div_of_nonneg_right hsave (log_pos hu').le).trans ?_
    exact le_of_eq (by field_simp [h₂.ne', (log_pos hu').ne'])

/-- Lines 520–523 and 713–735. The coset and Fourier mode count per
selection is N^b Q / volume. The conclusion is uniform over all nodes
and over all integral bases satisfying the product budget. -/
theorem real_actual_rectangular_dimensions {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) (b : ℕ) (C : ℝ) :
    let U := fun i => (auxU k (M i) : ℝ)
    ∃ δ g : ℕ → ℝ,
      (∀ c : ℝ, 0 < c → δ =o[atTop] (fun i => U i ^ (-c))) ∧
      Tendsto g atTop atTop ∧
      ∀ᶠ i in atTop, ∀ {w n H : ℕ} (x : Fin w → Fin b → ℤ) {t volume : ℝ},
        0 < w → w ≤ b → (∀ j, x j ≠ 0) → 0 ≤ t → 0 < volume →
        (D i) ^ (η + t * (w:ℝ)) * (∏ j, ‖x j‖) ≤ volume →
        1 ≤ (n:ℝ) → ((b*n:ℕ):ℝ) ≤ U i → 0 < H →
        log (H:ℝ) ≤ (n:ℝ) * (C * log (smoothR (M i))) →
        let N := M i ^ k
        let s := gridS k (M i)
        let d := Fintype.card (sliceData H (b*n) N s)
        let Q := ((∏ j, sideMultiplier (fun l => ‖x l‖) (D i) t η j : ℕ) : ℝ)
        let A := ((N:ℝ)^b * Q / volume)^n
        let I := (⌈volume / Q⌉₊ : ℝ)^n
        logb 2 (A * I * H) ≤ ((b*n*s:ℕ):ℝ) + logb 2 d + δ i ∧
        g i ≤ (((b*n*s:ℕ):ℝ) - logb 2 A - 2 * logb 2 H) / logb 2 (U i) := by
  intro U
  have h := floor_scale hm hd hr hl
  obtain ⟨δ,g,hδ,hg,hall⟩ := real_uniform_rectangular_dimensions hm hd hr hl hk hη b (2*C + 21*b + 1)
    (fun i => U i / smoothR (M i)) (fun c _ => original_dimension_error h hk c)
  refine ⟨δ,g,hδ,hg,?_⟩
  filter_upwards [hall, slice_grid_dimensions h hk, h.m_top.eventually (eventually_gt_atTop 0),
    hd.eventually (eventually_ge_atTop 1)] with i hnode hgrid hm₁ hd₁
  intro w n H x t volume hw hwb hx ht hv budget hn hnU hH hcore N s d Q A I
  obtain ⟨hsize,haux⟩ := hgrid H n b hH hn hnU C hcore
  have hn' : (n:ℝ) ≤ U i := (Nat.cast_le.mpr
    (Nat.le_mul_of_pos_left n (hw.trans_le hwb))).trans hnU
  have hq : 0 < Q := (gain_rectangle x n hw hx hd₁
    ht hη.le hv budget).2.1
  have hp : 0 < N := pow_pos hm₁ k
  have ha : 0 < A := by unfold A; positivity
  refine hnode (n := n) (A := A) (H := (H:ℝ)) (s := ((b*n*s:ℕ):ℝ)) (d := (d:ℝ))
    (original := (H:ℝ) * (N:ℝ)^(b*n)) x hw hwb hx ht hv budget hn hn' ha
    (Nat.cast_pos.mpr hH) (by positivity) hsize haux ?_
  change A * I * (H:ℝ) ≤ (H:ℝ) * (N:ℝ)^(b*n) * (((⌈volume / Q⌉₊ : ℝ) * Q) / volume)^n
  unfold A I
  rw [div_pow, div_pow, mul_pow, mul_pow, pow_mul]
  exact le_of_eq (by ring)

/-- Physical dimensions before paying for the padding. The mode and
coset index is recorded by its actual cardinality. -/
def RealGridShape (b level : ℕ) (D : ℝ) (k H m N s A I C : ℕ) (η β : ℝ) : Prop :=
  let U := auxU k level
  let R := smoothR level
  0 < H ∧ 0 < A ∧ 0 < I ∧ C = H ∧ N = level^k ∧ s = gridS k level ∧
  ∃ (n w : ℕ) (x : Fin w → Fin b → ℤ) (t volume : ℝ),
    0 < w ∧ w ≤ b ∧ (∀ j, x j ≠ 0) ∧ 0 ≤ t ∧ 0 < volume ∧
    D ^ (η + t * (w:ℝ)) * (∏ j, ‖x j‖) ≤ volume ∧
    m = b*n ∧ 1 ≤ (n:ℝ) ∧ m ≤ U ∧
    log (H:ℝ) ≤ (n:ℝ) * (β * log R) ∧
    let Q := ((∏ j, sideMultiplier (fun l => ‖x l‖) D t η j : ℕ) : ℝ)
    (I:ℝ) = (⌈volume / Q⌉₊ : ℝ)^n ∧
    (A:ℝ) = ((N:ℝ)^b * Q / volume)^n

theorem realShapeBudget {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) (b : ℕ) (β : ℝ) :
    ∃ δ g : ℕ → ℝ,
      (∀ c : ℝ, 0 < c → δ =o[atTop] (fun i => (auxU k (M i):ℝ)^(-c))) ∧
      Tendsto g atTop atTop ∧
      ∀ᶠ i in atTop, ∀ H m N s A I C : ℕ, RealGridShape b (M i) (D i) k H m N s A I C η β →
      0 < A ∧ 0 < I ∧ 0 < C ∧
      logb 2 ((A:ℝ)*I*C) ≤ ((m*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H m N s)) + δ i ∧
      g i ≤ (((m*s:ℕ):ℝ) - logb 2 A - 2 * logb 2 C) / logb 2 (auxU k (M i)) := by
  obtain ⟨δ,g,hδ,hg,run⟩ := real_actual_rectangular_dimensions hm hd hr hl hk hη b β
  refine ⟨δ,g,hδ,hg,?_⟩
  filter_upwards [run] with i run
  intro H m N s A I C shape
  obtain ⟨hH,hA,hI,rfl,rfl,rfl,n,w,x,t,v,hw,hwb,hx,ht,hv,hb,rfl,hn,hmU,hc,hrep,hcount⟩ := shape
  refine ⟨hA,hI,hH,?_⟩
  rw [hrep,hcount]
  exact run x hw hwb hx ht hv hb hn (Nat.cast_le.mpr hmU) hH hc

#print axioms realShapeBudget
end Q484.TraceNext

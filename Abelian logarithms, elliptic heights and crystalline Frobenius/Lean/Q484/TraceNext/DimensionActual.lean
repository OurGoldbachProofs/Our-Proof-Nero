import Q484.TraceNext.DimensionGrid
import Q484.TraceNext.DimensionUniform

namespace Q484.TraceNext
open Q484.Tensor Q484.Scales Q484.Smooth Real Filter Asymptotics
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Lines 520–523 and 713–735. The coset and Fourier mode count per
selection is N^b Q / volume. The conclusion is uniform over all nodes
and over all integral bases satisfying the product budget. -/
theorem actual_rectangular_dimensions {M D : ℕ → ℕ} (h : PaperScale M D)
    {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) (b : ℕ) (C : ℝ) :
    let U := fun i => (auxU k (M i) : ℝ)
    ∃ δ g : ℕ → ℝ,
      (∀ c : ℝ, 0 < c → δ =o[atTop] (fun i => U i ^ (-c))) ∧
      Tendsto g atTop atTop ∧
      ∀ᶠ i in atTop, ∀ {w n H : ℕ} (x : Fin w → Fin b → ℤ) {t volume : ℝ},
        0 < w → w ≤ b → (∀ j, x j ≠ 0) → 0 ≤ t → 0 < volume →
        (D i : ℝ) ^ (η + t * (w:ℝ)) * (∏ j, ‖x j‖) ≤ volume →
        1 ≤ (n:ℝ) → ((b*n:ℕ):ℝ) ≤ U i → 0 < H →
        log (H:ℝ) ≤ (n:ℝ) * (C * log (smoothR (M i))) →
        let N := M i ^ k
        let s := gridS k (M i)
        let d := Fintype.card (sliceData H (b*n) N s)
        let Q := ((∏ j, sideMultiplier (fun l => ‖x l‖) (D i : ℝ) t η j : ℕ) : ℝ)
        let A := ((N:ℝ)^b * Q / volume)^n
        let I := (⌈volume / Q⌉₊ : ℝ)^n
        logb 2 (A * I * H) ≤ ((b*n*s:ℕ):ℝ) + logb 2 d + δ i ∧
        g i ≤ (((b*n*s:ℕ):ℝ) - logb 2 A - 2 * logb 2 H) / logb 2 (U i) := by
  intro U
  obtain ⟨δ,g,hδ,hg,hall⟩ := uniform_rectangular_dimensions h hk hη b (2*C + 21*b + 1)
    (fun i => U i / smoothR (M i)) (fun c _ => original_dimension_error h hk c)
  refine ⟨δ,g,hδ,hg,?_⟩
  filter_upwards [hall, slice_grid_dimensions h hk, h.m_top.eventually (eventually_gt_atTop 0),
    h.D_top.eventually (eventually_ge_atTop 1)] with i hnode hgrid hm hd
  intro w n H x t volume hw hwb hx ht hv budget hn hnU hH hcore N s d Q A I
  obtain ⟨hsize,haux⟩ := hgrid H n b hH hn hnU C hcore
  have hn' : (n:ℝ) ≤ U i := (Nat.cast_le.mpr
    (Nat.le_mul_of_pos_left n (hw.trans_le hwb))).trans hnU
  have hq : 0 < Q := (gain_rectangle x n hw hx (by exact_mod_cast hd : 1 ≤ (D i:ℝ))
    ht hη.le hv budget).2.1
  have hp : 0 < N := pow_pos hm k
  have ha : 0 < A := by unfold A; positivity
  refine hnode (n := n) (A := A) (H := (H:ℝ)) (s := ((b*n*s:ℕ):ℝ)) (d := (d:ℝ))
    (original := (H:ℝ) * (N:ℝ)^(b*n)) x hw hwb hx ht hv budget hn hn' ha
    (Nat.cast_pos.mpr hH) (by positivity) hsize haux ?_
  change A * I * (H:ℝ) ≤ (H:ℝ) * (N:ℝ)^(b*n) * (((⌈volume / Q⌉₊ : ℝ) * Q) / volume)^n
  unfold A I
  rw [div_pow, div_pow, mul_pow, mul_pow, pow_mul]
  exact le_of_eq (by ring)

end Q484.TraceNext

import Q484.MovingCompare.FullScale
import Q484.Stopping.JointGridInput
import Q484.Stopping.NodeMatrix
import Q484.Smooth.GlobalLabelCoefficient

namespace Q484.CompareFull
open Filter Q484.Scales Q484.Stopping Q484.Smooth Q484.Compression Q484.Corners
open Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

/-- The constant in the original O(m log m) need not equal k+6. -/
theorem principalSampledBounds {κ : Type} [Fintype κ] [DecidableEq κ]
    {m N : ℕ} [NeZero N] (S : AddSubgroup (κ → ZMod N)) [Fintype S]
    (h : κ → ℂ) (C : ℝ)
    (T : Matrix (Multiplicative (κ → ZMod N)) (Multiplicative S × Fin m) ℂ)
    (ht : T * sampleJets (latticePair S) (latticeNode h) m = 1)
    (ht' : sampleJets (latticePair S) (latticeNode h) m * T = 1)
    (ha : ∀ p f, ‖sampleJets (latticePair S) (latticeNode h) m p f‖ ≤
      Real.exp (C*m*Real.log m))
    (hd : ∀ f p, ‖T f p‖ ≤ Real.exp (C*m*Real.log m)) :
    sampledBounds h m ⌈C⌉₊ N S := by
  have hl : 0 ≤ Real.log (m:ℝ) := by
    rcases Nat.eq_zero_or_pos m with he|he
    · simp [he]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ m from he))
  have he : Real.exp (C*m*Real.log m) ≤ Real.exp (((⌈C⌉₊:ℝ)+6)*m*Real.log m) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [Nat.le_ceil C]) (Nat.cast_nonneg _)) hl)
  exact ⟨T,ht,ht',fun p f => (ha p f).trans he,fun f p => (hd f p).trans he⟩

theorem principalCondition {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (a : ℕ) (z : ℝ) (hz : 2 ≤ z) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m^k
    let β := Fin ⌈X m^3⌉₊
    let full := collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)
    let n := d^k*full.card
    let κ := Fin k → Fin d
    let F := ↥full → Multiplicative (κ → ZMod N)
    let Wexp := (m:ℝ)*smoothR m
    ∀ [NeZero N] (coord : Fin n ≃ ↥full × κ) (S : AddSubgroup (κ → ZMod N)) [Fintype S]
      (h : κ → ℂ), sampledBounds h m a N S →
    let H₀ := fun (r : ↥full) (p : Fin n) => if (coord p).1 = r then h (coord p).2 else 0
    0 < n ∧ 0 ≤ Wexp ∧ Wexp ≤ (m:ℝ) * smoothR m ^ (z-1) ∧
    ∃ (f : (Fin n → Fin N) ↪ F) (A : Matrix (↥full → Fin m × Multiplicative S) F ℂ)
      (D : Matrix F (↥full → Fin m × Multiplicative S) ℂ),
      D * A = 1 ∧
      (∀ y i, A y (f i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
        (∑ p, ((i p).val : ZMod N) * globalLabelValue S coord r (y r).2 p).val / N) *
        characterJet m (∑ p, ((i p).val : ℂ) * H₀ r p) (y r).1) ∧
      (∀ y i, ‖A y i‖ ≤ (2:ℝ)^Wexp) ∧ (∀ i y, ‖D i y‖ ≤ (2:ℝ)^Wexp) := by
  filter_upwards [node_matrix scale (by omega : 0 < k+a), full_scale scale (k+a),
    full_scale scale k, scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)]
    with i hm hf hf₀ hm₀ hr
  intro m N β full n κ F Wexp nz coord S _ h hs H₀
  have hc : full.card = ⌈X m^3⌉₊^k := by
    simp only [full, collapsedFull, Finset.card_map, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, β]
  have hpos : 0 < full.card := hc.symm ▸ hf₀.1
  have hB : 1 ≤ ⌈X m^3⌉₊ := by
    by_contra! he
    rw [hc, show ⌈X m^3⌉₊ = 0 by omega, zero_pow (by omega : k ≠ 0)] at hpos
    omega
  have hcard : Fintype.card ↥full ≤ auxU (k+a) m := by
    rw [Fintype.card_coe,hc]
    exact (Nat.pow_le_pow_right hB (Nat.le_add_right k a)).trans hf.2.1
  have hr' : 1 ≤ smoothR m := hr
  have hl : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ m from hm₀))
  have hb : Real.exp (((a:ℝ)+6)*m*Real.log m) ^ Fintype.card ↥full ≤ (2:ℝ)^Wexp := by
    have h₁ := hm _ hcard
    rw [pow_one] at h₁
    refine le_trans (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg m)) hl)) _) h₁
    rw [Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨D,hda,_,ha,hd',hA⟩ := joint_grid_input S h hs coord.toEmbedding
  refine ⟨Nat.mul_pos (pow_pos hd k) hpos, mul_nonneg (Nat.cast_nonneg _) (smoothR_pos _).le,
    mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m),jointFrequency coord.toEmbedding,
    jointMatrix (fun _ : ↥full => sampleForward (latticePair S) (latticeNode h) m),
    D,hda,hA,fun y j => (ha y j).trans hb,fun j y => (hd' j y).trans hb⟩
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr'
    (by linarith : (1:ℝ) ≤ z-1)

#print axioms principalCondition
end Q484.CompareFull

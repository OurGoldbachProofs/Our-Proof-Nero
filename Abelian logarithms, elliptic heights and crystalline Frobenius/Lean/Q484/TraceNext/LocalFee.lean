import Q484.Compression.BoxCost
import Q484.TraceNext.TileBoundary

namespace Q484.TraceNext
open Q484.Tensor Q484.Smooth Q484.Compression Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ}
    {q : Fin n₀ → ℕ} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

/-- Apply the tile estimate to the full displacement envelope, including
the sum over all phase monomials. This charges the whole alphabet at once. -/
theorem localFee (U : ℕ) (V : ↥full → Fin n₀ → ℕ)
    (hU : ∀ l s i w a, (u.x l s i w a).natAbs ≤ U)
    (hV : ∀ w a j i, (u.Δ w a j i).natAbs ≤ V j i)
    (R : ℝ) (r err : ℕ) (hR : 2 ≤ R) (hr : R ≤ r) (hd : 0 < d₀)
    (hsize : ((2*r^3*full.card*(1+n₀) : ℕ):ℝ) ≤ R^16)
    (herr : (err:ℝ)*(2*R)^3 ≤ Fintype.card X)
    (hbd : ∀ j : ↥full, R^16 * (((∏ i, q i : ℕ):ℝ) / d₀ +
      ∑ i, ((Fintype.card κ * (U * V j i) : ℕ):ℝ) / (N * q i : ℕ)) ≤ 1) :
    let Y := (((JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) ×
      ((↥full → AddChar (faceBox (fun i => N * q i)) ℂ) × (↥full → D))) ×
      (↥full → Fin (tileRows d₀ (∏ i, q i))))
    ∃ fee : ℕ, (∀ l, u.cost l ≤ fee) ∧
      ((err + fee : ℕ):ℝ) * R^3 ≤ Fintype.card Y := by
  intro Y
  have h0 : 0 ≤ R := by linarith
  let L := 2*r^3*full.card*(1+n₀)
  have hQ : 0 < ∏ i, q i := Finset.prod_pos fun i _ => u.hq i
  have hrows : L ≤ tileRows d₀ (∏ i, q i) := by
    have h := hbd u.j₀
    have h₁ : (L:ℝ) * (((∏ i, q i : ℕ):ℝ) / d₀) ≤ 1 :=
      (mul_le_mul hsize (le_add_of_nonneg_right (by positivity)) (by positivity)
        (by positivity)).trans h
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hd), one_mul] at h₁
    exact Nat.le_of_mul_le_mul_right ((show L * (∏ i, q i) ≤ d₀ by exact_mod_cast h₁).trans
      (tileRows_cover d₀ _ hQ)) hQ
  have hface (j : ↥full) (i : Fin n₀) : L * (Fintype.card κ * (U * V j i)) ≤ N * q i := by
    have hterm := Finset.single_le_sum (s := Finset.univ)
      (f := fun a => ((Fintype.card κ * (U * V j a) : ℕ):ℝ) / (N * q a : ℕ))
      (fun _ _ => by positivity) (Finset.mem_univ i)
    have h₁ : (L:ℝ) * (((Fintype.card κ * (U * V j i) : ℕ):ℝ) / (N * q i : ℕ)) ≤ 1 :=
      (mul_le_mul hsize (hterm.trans (le_add_of_nonneg_left (by positivity)))
        (by positivity) (by positivity)).trans (hbd j)
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos (N * q i))), one_mul] at h₁
    exact_mod_cast h₁
  let fee := boxFee D κ W k m J d₀ N full q U V
  refine ⟨fee, fun l => u.cost_le l U V (hU l) hV, ?_⟩
  have hfee : 2 * (fee:ℝ) * (r:ℝ)^3 ≤ Fintype.card Y := by
    exact_mod_cast boxFee_ratio D κ W k m J d₀ N full q U V r L le_rfl hrows hface
  have hfee' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hr 3)
    (by positivity : 0 ≤ 2 * (fee:ℝ))).trans hfee
  obtain ⟨i,p,hip,_,_,_⟩ := u.grid le_rfl
  have hX : Fintype.card X ≤ Fintype.card Y := by
    have h := Matrix.rank_mul_le_left p i
    rw [hip, Matrix.rank_one] at h
    exact h.trans p.rank_le_card_width
  rw [Nat.cast_add]
  linarith only [hfee', herr, (show (Fintype.card X:ℝ) ≤ Fintype.card Y by exact_mod_cast hX),
    show 0 ≤ (err:ℝ)*R^3 by positivity]

end Q484.TraceNext

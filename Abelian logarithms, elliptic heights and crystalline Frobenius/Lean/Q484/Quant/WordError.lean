import Q484.Quant.WordEpsilon
import Q484.Quant.WordSecond
import Q484.Quant.WordQ
import Q484.Quant.PaperTrace
import Q484.Quant.DiscCardActual

namespace Q484.Quant
open Q484.Tensor Q484.Smooth Q484.Scales Filter Real
open scoped Classical

theorem word_add_errors {U x y : ℝ} (hu : 8 ≤ U)
    (hx : x ≤ (2:ℝ)^(-(U^390))) (hy : y ≤ (2:ℝ)^(-(U^390))) :
    x + y ≤ (2:ℝ)^(-(U^380)) := by
  have h1 : 1 ≤ U := by linarith
  have hd : -(U^390) + 1 ≤ -(U^380) := by
    have hm := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ U^380)
    have he := pow_le_pow_right₀ h1 (show 381 ≤ 390 by decide)
    rw [pow_succ] at he
    linarith only [hm, he, one_le_pow₀ h1 (n := 380)]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hd)
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  linarith only [hx,hy]

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000 in
theorem word_error {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a α : ℝ} (ha : 0 < a) (hα : 0 < α)
    (C : ℝ) (E : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    {β γ η : ℝ} (hb : 0 < β) (hc : 0 ≤ γ) (hd : β+γ+3 < η) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let t := U^100
      let q := upperQ α (m i) (D i)
      let P := precision a (m i) (D i)
      let R := smoothR (m i)
      let b₀ := (2:ℝ)^(-((U:ℝ)^380))
      let tol := (2:ℝ)^(-((U:ℝ)^350))
      ∀ {F : Type} [Field F] [NumberField F] {H m₀ N s₀ : ℕ}
        (s : Finset (Ideal (NumberField.RingOfIntegers F))) (gridSize : ℕ) (B : ℝ),
        s.card ≤ Module.finrank ℚ F → Module.finrank ℚ F ≤ m i^E →
        m₀*s₀ ≤ U → Fintype.card (sliceData H m₀ N s₀) ≤ 2^U →
        gridSize ≤ m i^4 → 1 ≤ B → B ≤ (2:ℝ)^((m i:ℝ) * R^C) →
        let ε := 1 / (2 : ℝ)^(U^400) * Real.sqrt (∑ a, ‖exactTest N s₀ m₀ H a‖^2)
        let err₀ := discTraceError P R β γ η
        Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t)) * (t * ε * (1 + ε) ^ t) +
          Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
            (Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t)) * B ^ t) +
          (∑ _v ∈ s, ∑ _i : V → Fin gridSize, err₀) + b₀ ≤ tol := by
  filter_upwards [word_q h k hα C, disc_error_sum h k E 4 (Fintype.card V) hb hc hd,
    h.D_top.eventually (eventually_ge_atTop 1), h.m_top.eventually (grid_size hk E),
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 8)] with i hq herr hD hg hu
  intro U t q P R b₀ tol F _ _ H m₀ N s₀ s gridSize B hs hf hstep hw hn hB hB' ε err₀
  have hu' : 8 ≤ U := hu
  have hu8 : 8 ≤ (U:ℝ) := by exact_mod_cast hu'
  have hP : (m i : ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (show (1:ℝ) ≤ D i by exact_mod_cast hD) (by positivity : 0 ≤ 2*a))
  have hq' : (t:ℝ)*((m i:ℝ)*R^C)+(U:ℝ)^395 ≤ q := by
    unfold t
    rw [Nat.cast_pow]
    exact hq
  have hx := word_epsilon hu' hstep (show t ≤ U^100 from le_rfl) hw
  have hy := word_second (F := F) hu' hstep (show t ≤ U^100 from le_rfl) hw (hf.trans hg) hB hB' hq'
  exact paper_trace_error hu8 (word_add_errors hu8 hx hy)
    (herr P hP V _ s gridSize (hs.trans hf) hn le_rfl) (le_refl b₀)

end Q484.Quant

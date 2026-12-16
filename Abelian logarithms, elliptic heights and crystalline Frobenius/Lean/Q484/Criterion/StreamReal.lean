import Q484.Criterion.OriginalApprox
import Q484.Tensor.EntryRelabel

namespace Q484.Criterion

open Q484.Tensor Q484.Spectral

variable {s d t : ℕ} {F : Type} [Field F] [NumberField F]

noncomputable def stationIdentity (u : Fin 3 → Fin s → Fin 2) (v : Fin 2 → Fin d) : ℂ := by
  classical
  exact if (∀ j, u j = u 0) ∧ (∀ j, v j = v 0) then 1 else 0

theorem stream_identity_prod (x : StationStreams s d t) :
    (identityPower s d t (streamEntries s d t x) : ℂ) =
      ∏ k, stationIdentity (x.1 k) (x.2 k) := by
  classical
  let p := fun k : Fin t => (∀ j, x.1 k j = x.1 k 0) ∧ (∀ j, x.2 k j = x.2 k 0)
  by_cases h : ∀ k, p k
  · have hi : identityPower s d t (streamEntries s d t x) = 1 :=
      (streamIdentity x).mpr fun k => ⟨(h k).1 1, (h k).1 2, (h k).2 1⟩
    rw [hi, Complex.ofReal_one]
    exact (Finset.prod_eq_one fun k _ => by unfold stationIdentity; exact if_pos (h k)).symm
  · have hi : identityPower s d t (streamEntries s d t x) = 0 := by
      unfold identityPower
      exact if_neg h
    obtain ⟨k, hk⟩ := not_forall.mp h
    rw [hi, Complex.ofReal_zero]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    unfold stationIdentity
    exact if_neg hk

set_option maxHeartbeats 800000 in
theorem stream_real_bounds (t : ℕ)
    (N : Matrix (Fin 3 → Fin s → Fin 2) (Fin 2 → Fin d) F)
    (σ₀ : F →ₐ[ℚ] ℂ) {B ε : ℝ} (hB : 1 ≤ B) (he : 0 ≤ ε)
    (size : ∀ (σ : F →ₐ[ℚ] ℂ) u v, ‖σ (N u v)‖ ≤ B)
    (err : ∀ u v, ‖stationIdentity u v - σ₀ (N u v)‖ ≤ ε) :
    let A := fun x : StationStreams s d t => pathTensor N x.1 x.2
    let Y := identityPower s d t ∘ streamEntries s d t
    ‖traceVector Y - traceVector (fun j => (σ₀ (A j)).re)‖ ≤
      Real.sqrt (Fintype.card (StationStreams s d t)) * (t * ε * (1 + ε) ^ t) ∧
    ∀ σ, ‖embeddedArray A σ‖ ≤ Real.sqrt (Fintype.card (StationStreams s d t)) * B ^ t := by
  intro A Y
  have hb : 0 ≤ B := zero_le_one.trans hB
  have ev (σ : F →ₐ[ℚ] ℂ) (x : StationStreams s d t) :
      σ (A x) = ∏ k, σ (N (x.1 k) (x.2 k)) := by
    simp only [A, pathTensor, Matrix.of_apply, map_prod]
  constructor
  · apply corrected_frob_bound _ _ (by positivity)
    intro x
    change ‖(Y x : ℂ) - ((σ₀ (A x)).re : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h := Complex.abs_re_le_norm ((Y x : ℂ) - σ₀ (A x))
    rw [Complex.sub_re, Complex.ofReal_re] at h
    refine h.trans ?_
    rw [ev, show (Y x : ℂ) = _ from stream_identity_prod x]
    have hid (k : Fin t) : ‖stationIdentity (x.1 k) (x.2 k)‖ ≤ 1 := by
      unfold stationIdentity
      split <;> simp
    apply corrected_product_error (show 1 ≤ 1 + ε by linarith) he
    · exact fun k => (hid k).trans (by linarith)
    · intro k
      have ht := norm_sub_le (stationIdentity (x.1 k) (x.2 k))
        (stationIdentity (x.1 k) (x.2 k) - σ₀ (N (x.1 k) (x.2 k)))
      rw [sub_sub_cancel] at ht
      exact ht.trans (add_le_add (hid k) (err _ _))
    · exact fun k => err _ _
  · intro σ
    have hh := corrected_frob_bound (embeddedArray A σ) 0 (b := B ^ t) (by positivity)
    rw [sub_zero] at hh
    apply hh
    intro x
    change ‖σ (A x) - 0‖ ≤ _
    rw [sub_zero, ev, norm_prod]
    calc
      _ ≤ ∏ _k : Fin t, B := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
        exact fun _ _ => size σ _ _
      _ = _ := by simp

end Q484.Criterion


import Q484.TraceNext.LocalFee
import Q484.TraceNext.LocalBoundary

namespace Q484.TraceNext
open Q484.Tensor Q484.Smooth Q484.Compression Q484.Readout Q484.Scales Filter
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem localFeeAtScale {seq deg : ℕ → ℕ} (h : PaperScale seq deg) (k₁ : ℕ)
    {w : ℕ} (hw : 0 < w) {η : ℝ} (hη : 0 < η) (C c : ℝ) :
    ∀ᶠ i in atTop,
      let R := smoothR (seq i)
      ∀ {σ Ξ X D κ W : Type} [Fintype σ] [DecidableEq σ]
        {k m J d₀ N b : ℕ} {full : Finset σ} {q : Fin w → ℕ}
        [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
        [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
        [∀ j, NeZero (N * q j)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)
        (U : Fin k₁ → ℕ) (V : ↥full → Fin w → ℕ) (x : Fin w → Fin b → ℤ)
        (a : ℝ) (r err : ℕ),
        (∀ l s j p g, (u.x l s j p g).natAbs ≤ ∏ t, U t) →
        (∀ p g j t, (u.Δ p g j t).natAbs ≤ V j t) →
        N = (seq i)^k₁ → q = sideMultiplier (fun j => ‖x j‖) (deg i) (a*k₁) η →
        (∀ j, x j ≠ 0) → 0 < d₀ → 0 ≤ a →
        (deg i:ℝ)^(η + a*k₁*(w:ℝ)) * (∏ j, ‖x j‖) ≤ (d₀:ℝ) →
        (∀ t, (U t:ℝ) ≤ (seq i:ℝ)*(deg i:ℝ)^a*R^C) →
        (Fintype.card κ:ℝ) ≤ R^c → (∀ j t, (V j t:ℝ) ≤ ‖x t‖) →
        2 ≤ R → R ≤ r → ((2*r^3*full.card*(1+w) : ℕ):ℝ) ≤ R^16 →
        (err:ℝ)*(2*R)^3 ≤ Fintype.card X →
        let Y := (((JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) ×
          ((↥full → AddChar (faceBox (fun j => N * q j)) ℂ) × (↥full → D))) ×
          (↥full → Fin (tileRows d₀ (∏ j, q j))))
        ∃ fee : ℕ, (∀ l, u.cost l ≤ fee) ∧
          ((err + fee : ℕ):ℝ) * R^3 ≤ Fintype.card Y := by
  filter_upwards [localBoundary h k₁ hw hη C c] with i boundary
  intro R σ Ξ X D κ W _ _ k m J d₀ N b full q _ _ _ _ _ _ _ _ _ _ u U V x a r err
    hU hV hN hq hx hd ha budget hu hb hv hR hr hsize herr
  refine localFee u (∏ t, U t) V hU hV R r err hR hr hd hsize herr ?_
  intro j
  rw [hN, hq]
  exact boundary x d₀ a U (Fintype.card κ) (V j) hx hd ha budget hu hb (hv j)

theorem localFeeUniform {seq deg : ℕ → ℕ} (h : PaperScale seq deg) (k₁ : ℕ)
    (wmax : ℕ) {η : ℝ} (hη : 0 < η) (C c : ℝ) :
    ∀ᶠ i in atTop, ∀ w : ℕ, 0 < w → w ≤ wmax →
      let R := smoothR (seq i)
      ∀ {σ Ξ X D κ W : Type} [Fintype σ] [DecidableEq σ]
        {k m J d₀ N b : ℕ} {full : Finset σ} {q : Fin w → ℕ}
        [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
        [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
        [∀ j, NeZero (N * q j)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)
        (U : Fin k₁ → ℕ) (V : ↥full → Fin w → ℕ) (x : Fin w → Fin b → ℤ)
        (a : ℝ) (r err : ℕ),
        (∀ l s j p g, (u.x l s j p g).natAbs ≤ ∏ t, U t) →
        (∀ p g j t, (u.Δ p g j t).natAbs ≤ V j t) →
        N = (seq i)^k₁ → q = sideMultiplier (fun j => ‖x j‖) (deg i) (a*k₁) η →
        (∀ j, x j ≠ 0) → 0 < d₀ → 0 ≤ a →
        (deg i:ℝ)^(η + a*k₁*(w:ℝ)) * (∏ j, ‖x j‖) ≤ (d₀:ℝ) →
        (∀ t, (U t:ℝ) ≤ (seq i:ℝ)*(deg i:ℝ)^a*R^C) →
        (Fintype.card κ:ℝ) ≤ R^c → (∀ j t, (V j t:ℝ) ≤ ‖x t‖) →
        2 ≤ R → R ≤ r → ((2*r^3*full.card*(1+w) : ℕ):ℝ) ≤ R^16 →
        (err:ℝ)*(2*R)^3 ≤ Fintype.card X →
        let Y := (((JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) ×
          ((↥full → AddChar (faceBox (fun j => N * q j)) ℂ) × (↥full → D))) ×
          (↥full → Fin (tileRows d₀ (∏ j, q j))))
        ∃ fee : ℕ, (∀ l, u.cost l ≤ fee) ∧
          ((err + fee : ℕ):ℝ) * R^3 ≤ Fintype.card Y := by
  have allRanks := eventually_all.mpr (fun j : Fin wmax =>
    localFeeAtScale h k₁ (Nat.succ_pos j.val) hη C c)
  filter_upwards [allRanks] with i hi
  rintro (_|w) hw hb
  · omega
  exact hi ⟨w, by omega⟩

end Q484.TraceNext


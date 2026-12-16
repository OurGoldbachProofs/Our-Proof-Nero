import Q484.Height.StageGrid

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Criterion Q484.Stopping MvPolynomial Filter
open scoped Classical
noncomputable section
variable {I J K : Type} [Field K] [CharZero K]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem residual_of_stage_counts [Finite I] [Finite J]
    (fst snd : J → I) (e n : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (v : I → ℂ × ℂ) (z : J → ℂ)
    (p : MvPolynomial (MarkIndex I J) ℚ) (fp : K)
    (a : MarkIndex I J → ℤ) (r : ℕ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (b : ℕ) (H : ℕ → ℕ → ℤ) (ε : ℕ → ℕ → ℝ) (j : ℕ → ℕ)
    (scale : ℕ → ℕ) (growth : Tendsto scale atTop atTop)
    (bounds : ∀ᶠ l : ℕ in atTop, ∀ i < j l,
      H l i ≤ ((2^((scale l)^4) : ℕ) : ℤ) ∧ ε l i ≤ ((2:ℝ)^(2*(scale l)^5))⁻¹)
    {G P C : ℕ → Type*} (s : ∀ a, Finset (G a)) (u : ∀ a, Finset (C a))
    (m : ℕ → ℕ) (E : ∀ a, G a → C a → Prop) (R : ∀ a, G a → P a → Prop)
    (tests : ∀ b : MarkIndex I J → ℤ,
      ∀ᶠ a in atTop, (∃ y ∈ markedStage r (markNormalized fst snd e n U v z 0 0) (H a) (ε a) (j a), tensorAction (2*r) (markMatrix fst snd e n
        (fun i => ((b (.inl (i,0)) : ℂ), (b (.inl (i,1)) : ℂ)))
        (fun j => (b (.inr j) : ℂ))) y ∉ markedStage r (markNormalized fst snd e n U v z 0 0) (H a) (ε a) (j a)) →
        ∃ t : Finset (P a), t.Nonempty ∧
          (∀ i ∈ t, (s a).card ≤ 2 * ((s a).filter (fun g => R a g i)).card) ∧
          (∀ g ∈ s a, t.card ≤ 4 * (t.filter (R a g)).card →
            m a ≤ ((u a).filter (E a g)).card))
    (upper : ∀ᶠ a in atTop, (u a).Nonempty ∧ ∀ c ∈ u a,
      3 * ((u a).card * ((s a).filter (fun g => E a g c)).card) < (s a).card * m a)
  (arithmetic : ∀ᶠ l : ℕ in atTop, ∃ k, scale l ≤ k ∧ k ≤ 2*scale l ∧
      ∃ (N : ℕ) (m : Option (Fin N) → MarkIndex I J → ℂ) (d : Option (Fin N) → ℂ),
        m none = (fun i => (a i : ℂ)) ∧ (∀ i, ‖d i‖ ≤ (k:ℝ)^b) ∧
        (∀ i t, ‖m i t‖ ≤ (k:ℝ)^b) ∧
        Nonempty (TraceData fp
          (markedStage r (markNormalized fst snd e n U v z 0 0) (H l) (ε l) (j l))
          Φ d (fun i => aeval (m i) p) (fun i => markedSample r U (m i)) none
          (((2:ℝ)^(k^4))⁻¹))) :
    ∀ L : ℕ, ∃ l ≥ L, Nonempty (MarkedResidual fst snd e n U v z p fp a r Φ b l) := by
  apply residual_of_stages fst snd e n U v z p fp a r Φ b H ε j scale growth bounds _ arithmetic
  exact mark_stable_of_counts fst snd e n (2*r) atTop
    (fun l => markedStage r (markNormalized fst snd e n U v z 0 0) (H l) (ε l) (j l))
    s u m E R tests upper

end
end Q484.Height

import Q484.Height.CountGrid
import Q484.Height.MarkedChoice

namespace Q484.Height
open Q484.Main Q484.Crystal Q484.Readout Q484.Criterion Q484.Stopping MvPolynomial Filter
open scoped Classical
noncomputable section
variable {I J K : Type} [Field K] [CharZero K]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem residual_of_marked_choice [Finite I] [Finite J]
    (fst snd : J → I) (e n : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (v : I → ℂ × ℂ) (z : J → ℂ)
    (p : MvPolynomial (MarkIndex I J) ℚ) (fp : K)
    (a : MarkIndex I J → ℤ) (r : ℕ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (b : ℕ) (H : ℕ → ℕ → ℤ)
    (D : ℕ) (hD : D = Fintype.card (MarkWord I J (2*r))) (hU : U.det ≠ 0)
    (hH : ∀ᶠ l : ℕ in atTop, ∀ i < D, H l i ≤ (2:ℤ)^l)
    (supply : ∀ j : ℕ → ℕ,
      (∀ᶠ l in atTop, markStopped r D (markNormalized fst snd e n U v z 0 0) (H l) l (j l)) →
      ∃ (G P C : ℕ → Type) (s : ∀ a, Finset (G a)) (u : ∀ a, Finset (C a))
        (m : ℕ → ℕ) (E : ∀ a, G a → C a → Prop) (R : ∀ a, G a → P a → Prop),
    (∀ b : MarkIndex I J → ℤ,
      ∀ᶠ a in atTop, (∃ y ∈ markedStage r (markNormalized fst snd e n U v z 0 0) (H a) (stageError D a) (j a), tensorAction (2*r) (markMatrix fst snd e n
        (fun i => ((b (.inl (i,0)) : ℂ), (b (.inl (i,1)) : ℂ)))
        (fun j => (b (.inr j) : ℂ))) y ∉ markedStage r (markNormalized fst snd e n U v z 0 0) (H a) (stageError D a) (j a)) →
        ∃ t : Finset (P a), t.Nonempty ∧
          (∀ i ∈ t, (s a).card ≤ 2 * ((s a).filter (fun g => R a g i)).card) ∧
          (∀ g ∈ s a, t.card ≤ 4 * (t.filter (R a g)).card →
            m a ≤ ((u a).filter (E a g)).card))
    ∧ (∀ᶠ a in atTop, (u a).Nonempty ∧ ∀ c ∈ u a,
      3 * ((u a).card * ((s a).filter (fun g => E a g c)).card) < (s a).card * m a)
    ∧ ∀ᶠ l : ℕ in atTop, ∃ k, stageSize D l (j l) ≤ k ∧ k ≤ 2*stageSize D l (j l) ∧
      ∃ (N : ℕ) (m : Option (Fin N) → MarkIndex I J → ℂ) (d : Option (Fin N) → ℂ),
        m none = (fun i => (a i : ℂ)) ∧ (∀ i, ‖d i‖ ≤ (k:ℝ)^b) ∧
        (∀ i t, ‖m i t‖ ≤ (k:ℝ)^b) ∧
        Nonempty (TraceData fp
          (markedStage r (markNormalized fst snd e n U v z 0 0) (H l) (stageError D l) (j l))
          Φ d (fun i => aeval (m i) p) (fun i => markedSample r U (m i)) none
          (((2:ℝ)^(k^4))⁻¹))) :
    ∀ L : ℕ, ∃ l ≥ L, Nonempty (MarkedResidual fst snd e n U v z p fp a r Φ b l) := by
  obtain ⟨j,hg,hj,hb⟩ := choose_marked_sequence r D hD
    (markNormalized fst snd e n U v z 0 0) hU H hH
  obtain ⟨G,P,C,s,u,m,E,R,tests,upper,arithmetic⟩ := supply j hj
  exact residual_of_stage_counts fst snd e n U v z p fp a r Φ b H (stageError D) j
    (fun l => stageSize D l (j l)) hg hb s u m E R tests upper arithmetic

end
end Q484.Height

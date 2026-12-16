import Q484.Height.ResidualGrid
import Q484.Height.StagePivot
import Q484.Height.StageSym
import Q484.Height.StageSmall
import Q484.Height.MarkStability

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Criterion Q484.Stopping MvPolynomial Filter
open scoped Classical
noncomputable section
variable {I J K : Type} [Field K] [CharZero K]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

def markedStage (r : ℕ) (w : Col I J → ℂ)
    (H : ℕ → ℤ) (ε : ℕ → ℝ) (j : ℕ) : Submodule ℂ (MarkPower I J r) :=
  equationSpace ℂ (stageForms (symmetryForms (Col I J) (2*r))
    (pureCoordinates (2*r) w) H ε j)

theorem residual_of_stages
    (fst snd : J → I) (e n : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (v : I → ℂ × ℂ) (z : J → ℂ)
    (p : MvPolynomial (MarkIndex I J) ℚ) (fp : K)
    (a : MarkIndex I J → ℤ) (r : ℕ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (b : ℕ) (H : ℕ → ℕ → ℤ) (ε : ℕ → ℕ → ℝ) (j : ℕ → ℕ)
    (scale : ℕ → ℕ) (growth : Tendsto scale atTop atTop)
    (bounds : ∀ᶠ l : ℕ in atTop, ∀ i < j l,
      H l i ≤ ((2^((scale l)^4) : ℕ) : ℤ) ∧ ε l i ≤ ((2:ℝ)^(2*(scale l)^5))⁻¹)
    (stable : ∀ᶠ l : ℕ in atTop, ∀ u c,
      ∀ x ∈ markedStage r (markNormalized fst snd e n U v z 0 0) (H l) (ε l) (j l),
        tensorAction (2*r) (markMatrix fst snd e n u c) x ∈
          markedStage r (markNormalized fst snd e n U v z 0 0) (H l) (ε l) (j l))
    (arithmetic : ∀ᶠ l : ℕ in atTop, ∃ k, scale l ≤ k ∧ k ≤ 2*scale l ∧
      ∃ (N : ℕ) (m : Option (Fin N) → MarkIndex I J → ℂ) (d : Option (Fin N) → ℂ),
        m none = (fun i => (a i : ℂ)) ∧ (∀ i, ‖d i‖ ≤ (k:ℝ)^b) ∧
        (∀ i t, ‖m i t‖ ≤ (k:ℝ)^b) ∧
        Nonempty (TraceData fp
          (markedStage r (markNormalized fst snd e n U v z 0 0) (H l) (ε l) (j l))
          Φ d (fun i => aeval (m i) p) (fun i => markedSample r U (m i)) none
          (((2:ℝ)^(k^4))⁻¹))) :
    ∀ L : ℕ, ∃ l ≥ L, Nonempty (MarkedResidual fst snd e n U v z p fp a r Φ b l) := by
  intro L
  obtain ⟨l, hl, hsmall, hb, hs, k, hk, hk', N, m, d, ha, hd, hm, ⟨ht⟩⟩ :=
    ((growth.eventually (eventually_ge_atTop L)).and ((growth.eventually (stage_small (Fintype.card (Fin (2*r) → Col I J)))).and
      (bounds.and (stable.and arithmetic)))).exists
  let w := markNormalized fst snd e n U v z 0 0
  have hδ : 0 ≤ ((2:ℝ)^(2*(scale l)^5))⁻¹ := by positivity
  obtain ⟨rows,T,E,A,R,hker,he,hE,hdet,hR,hadj,hres,hbound⟩ :=
    stage_pivot _ _ (H l) (ε l) (j l) (2^((scale l)^4)) _ (pure_stage_hs (2*r) w)
      (pure_stage_hb (2*r) w _ _ _ _ (by exact Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2:ℕ)) _))
        (fun i hi => (hb i hi).1)) hδ (fun i hi => (hb i hi).2)
  exact ⟨scale l,hl,⟨⟨k,hk,hk',N,m,ha,d,hd,hm,markedStage r w (H l) (ε l) (j l),hs,
    rows,T,E,A,R,_,hker,he,hE,hdet,hR,hadj,hres,
    hbound.trans (hsmall _ _ le_rfl hδ le_rfl),ht⟩⟩⟩

end
end Q484.Height

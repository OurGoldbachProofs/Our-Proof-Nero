import Q484.HeightGrid.StageNear
import Q484.Height.MarkedChoice

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Main Q484.Stopping MvPolynomial Filter
variable {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem stopped_stage_near
    (r : ℕ) (row col : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hn : n ≠ 0) (hU : U.det ≠ 0)
    (p : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (ha : aeval (fun j => (a j : ℂ)) p ≠ 0)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z p)
    (d : ℕ) (hd : d = Fintype.card (MarkWord I J (2*r)))
    (H : ℕ → ℕ → ℤ) (hH : ∀ᶠ l : ℕ in atTop, ∀ i < d, H l i ≤ (2:ℤ)^l) :
    let w := markNormalized row col e n U v z 0 0
    ∃ j : ℕ → ℕ, Tendsto (fun l => stageSize d l (j l)) atTop atTop ∧
      (∀ᶠ l in atTop, markStopped r d w (H l) l (j l)) ∧
      ∀ D : ℕ, ∀ᶠ l in atTop,
        let scale := stageSize d l (j l)
        let W := markedStage r w (H l) (stageError d l) (j l)
        stageCutoff r row col e n U v z hn hU p a Φ ha read D ≤ scale ∧
        (∀ i < j l, H l i ≤ ((2^(scale^4) : ℕ) : ℤ) ∧ stageError d l i ≤ ((2:ℝ)^(2*scale^5))⁻¹) ∧
        ((∀ u c, ∀ x ∈ W, tensorAction (2*r) (markMatrix row col e n u c) x ∈ W) →
          ∀ k : ℕ, scale ≤ k → k ≤ 2*scale → ∀ L : ℕ, L ≤ k^D →
          W ⊓ LinearMap.ker Φ.toLinearMap < W ∧
          ∃ y : (MarkParam I J → Fin L) → MarkPower I J r, (∀ i, y i ∈ W) ∧
            (∀ i, Φ (y i) = 0) ∧
            (∀ i, ‖gridTensor row col r U p a (some i) - y i‖ ≤ ((2:ℝ)^(k^4))⁻¹)) := by
  intro w
  obtain ⟨j,growth,stop,prev⟩ := choose_marked_sequence r d hd w hU H hH
  refine ⟨j,growth,stop,?_⟩
  intro D
  filter_upwards [growth.eventually (eventually_ge_atTop
    (stageCutoff r row col e n U v z hn hU p a Φ ha read D)), prev] with l hl hp
  exact ⟨hl,hp,(eventually_atTop.1 (stage_near r row col e n U v z hn hU p a Φ ha read D)).choose_spec
    _ hl (H l) (stageError d l) (j l) hp⟩

end Q484.HeightGrid

import Q484.HeightFull.StoppedUpper
import Q484.HeightFull.ReceivingBatch
import Q484.SignedFull.FamilyStopped

namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Signed Filter MvPolynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

def StoppedBatches (row col : J → I) (e n : ℤ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (p : ℕ) [Fact p.Prime] (x : MarkParam I J → ℚ_[p]) : Prop :=
  ∀ f : MvPolynomial (MarkIndex I J) ℚ, f ≠ 0 → aeval (projectMarks x) f = 0 →
    ∀ a : MarkIndex I J → ℤ, aeval (fun i => (a i : ℂ)) f ≠ 0 →
    ∀ (r : ℕ) (c : (Fin (2*r) → Col I J) → ℚ),
      let Φ := continuousRationalFunctional ℂ c
      (∀ y, Φ (markedSample r U y) = U.det ^ r * aeval y f) →
      let d := Fintype.card (MarkWord I J (2*r))
      let w := markNormalized row col (e:ℂ) (n:ℂ) U v z 0 0
      ∃ H : ℕ → ℕ → ℤ, (∀ᶠ l : ℕ in atTop, ∀ i < d, H l i ≤ (2:ℤ)^l) ∧
      ∀ j : ℕ → ℕ, (∀ᶠ l in atTop, markStopped r d w (H l) l (j l)) →
        let W := fun l => markedStage r w (H l) (stageError d l) (j l)
        let scale := fun l => stageSize d l (j l)
        StoppedOrbit row col e n r w H j ∧
        ∃ D : ℕ, ∀ᶠ l in atTop, ∃ m, scale l ≤ m ∧ m ≤ 2*scale l ∧
          ∃ t b : ℕ, t*b+1 ≤ m^D ∧
          ReceivingBatch row col r f a p x U (W l) Φ (((2:ℝ)^(m^4))⁻¹) t b

set_option maxHeartbeats 1800000 in
theorem StoppedBatches.grids {row col : J → I} {e n : ℤ}
    {U : Matrix (Fin 2) (Fin 2) ℂ} {v : I → ℂ × ℂ} {z : J → ℂ}
    {p : ℕ} [Fact p.Prime] {x : MarkParam I J → ℚ_[p]}
    (batch : StoppedBatches row col e n U v z p x) (hn : n ≠ 0) (hU : U.det ≠ 0) :
    HasMarkedGrids U (projectMarks x) := by
  refine cm_grids_of_residuals row col (e:ℂ) (n:ℂ) U v z _ (by exact_mod_cast hn) hU ?_
  refine family_residuals_of_stopped row col (e:ℂ) (n:ℂ) U v z x hU ?_
  intro f hf hz a ha r c Φ read d w
  obtain ⟨H,hH,work⟩ := batch f hf hz a ha r c read
  refine ⟨H,hH,?_⟩
  intro j stop W scale
  obtain ⟨orbit,D,jets⟩ := work j stop
  refine ⟨orbit.stable hn hH stop,D,?_⟩
  filter_upwards [jets] with l hl
  obtain ⟨m,lower,upper,t,b,degree,data⟩ := hl
  exact ⟨m,lower,upper,t*b+1,degree,
    receiving_batch_trace row col r f a p x U (W l) Φ _ t b ha data hz⟩

end Q484.Height

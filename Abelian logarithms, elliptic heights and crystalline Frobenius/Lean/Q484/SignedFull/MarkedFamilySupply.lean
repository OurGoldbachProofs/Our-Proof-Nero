import Q484.HeightFull.StoppedUpper
import Q484.SignedFull.MarkedFamilyMatrix
import Q484.SignedFull.FamilyStopped

namespace Q484.Signed
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Height Filter MvPolynomial
variable {E : Type} [Field E] [CharZero E]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

def CMStoppedMatrices (row col : J → I) (e n : ℤ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (x : MarkParam I J → E) : Prop :=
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
          CMMatrixBatch row col r f a x U (W l) Φ (((2:ℝ)^(m^4))⁻¹) t b


end Q484.Signed

namespace Q484.Signed
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Height Filter MvPolynomial
open scoped Classical
variable {I J K : Type} [Field K] [CharZero K] [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

inductive CMPhysicalSupply (row col : J → I) (x : MarkParam I J → K) : Prop where
  | make {E : Type} [Field E] [CharZero E] [Fintype I] [DecidableEq I]
    (ι : E →ₐ[ℚ] K) (y : MarkParam I J → E) (matchesFrame : ι ∘ y = x)
    (e n : ℤ) (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hn : n ≠ 0) (hU : U.det ≠ 0) (batch : CMStoppedMatrices row col e n U v z y) :
    CMPhysicalSupply row col x

private theorem moveTrace {D T E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [Field E] {fp : E} {gp : K} {W : Submodule ℂ D} {Φ : D →L[ℂ] ℂ}
    {d f : T → ℂ} {Z : T → D} {a : T} {radius : ℝ}
    (t : TraceData fp W Φ d f Z a radius) (hz : fp = 0) :
    Nonempty (TraceData gp W Φ d f Z a radius) := by
  exact ⟨{ t with congruent := fun _ => t.congruent hz }⟩

set_option maxHeartbeats 2000000 in
theorem CMPhysicalSupply.grids {row col : J → I} {x : MarkParam I J → K}
    (s : CMPhysicalSupply row col x) : ∃ U, HasMarkedGrids U (projectMarks x) := by
  cases s with
  | @make E _ _ _ _ ι y eq e n U v z hn hU batch =>
    subst x
    refine ⟨U, cm_grids_of_residuals row col (e:ℂ) (n:ℂ) U v z _ (by exact_mod_cast hn) hU ?_⟩
    refine family_residuals_of_stopped row col (e:ℂ) (n:ℂ) U v z (ι ∘ y) hU ?_
    intro f hf hz a ha r c Φ read d w
    have hy : aeval (projectMarks y) f = 0 := by
      apply ι.injective
      rw [map_zero]
      change (ι.comp (aeval (projectMarks y))) f = 0
      rw [MvPolynomial.comp_aeval]
      exact hz
    obtain ⟨H,hH,work⟩ := batch f hf hy a ha r c read
    refine ⟨H,hH,?_⟩
    intro j stop W scale
    obtain ⟨orbit,D,jets⟩ := work j stop
    refine ⟨orbit.stable hn hH stop,D,?_⟩
    filter_upwards [jets] with l hl
    obtain ⟨m,lower,upper,t,b,degree,data⟩ := hl
    obtain ⟨T⟩ := CMMatrixBatch.trace row col r f a y U (W l) Φ _ t b data ha hy
    exact ⟨m,lower,upper,t*b+1,degree,moveTrace T hy⟩

#print axioms CMPhysicalSupply.grids
end Q484.Signed

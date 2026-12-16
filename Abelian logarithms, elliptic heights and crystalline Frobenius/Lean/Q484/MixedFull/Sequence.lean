import Q484.MixedFull.Comparison
import Q484.MixedFull.MarkedWitness
namespace Q484.CompareFull
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384


open NumberField


open Q484.Mixed Q484.OneEquation Q484.Main
open scoped Matrix
theorem mixed_grid_sequence (B : Type) [Field B] [NumberField B] [Algebra B ℂ]
    (imag : B) (himag : imag^2 = -1) {M deg : ℕ → ℕ} (scale : PaperScale M deg)
    {ι : Type} [Fintype ι] [DecidableEq ι] {k d : ℕ} (hk : 2 ≤ k)
    (ιe : Fin d ≃ Letter ι) (τ : ℂ) (U : Matrix ι ι ℂ)
    (A : (Fin k → Fin d) → MvPolynomial ι ℚ) (h : Fin d → ℂ)
    (p : ℕ) [Fact p.Prime]
    (witness : ∀ (ex : ℕ) (t : ℝ), ∃ᶠ j in atTop, ¬ p ∣ M j ∧
        ∃ S : AddSubgroup ((Fin k → Fin d) → ZMod ((M j)^k)), S.index = M j ∧
          (∀ [NeZero ((M j)^k)] [Fintype S],
            Q484.Stopping.sampledBounds (fun x => ∏ i, h (x i)) (M j) k ((M j)^k) S) ∧
          GridTest k (jetFin ιe) (algebraMap ℚ ℂ) ((periodDiagonal τ U).submatrix ιe ιe)
            A (M j) (deg j) ex t S)
    (e : ℕ) (z : ℝ) (hz : 41 ≤ z)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (power : ℕ) (E₀ c K₀ C₀ : ℝ),
    2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c →
    10*c ≤ z → 0 ≤ C₀ →
    ∀ (b₀ cGrid : ℝ), b₀+2 ≤ cGrid → ∃ t : ℝ, 0 < t ∧ ∀ ex : ℕ, ∃ᶠ j in atTop,
      MixedNodeGrid B imag M (fun i => (deg i : ℝ)) k d p e power E₀ z K₀ C₀ accuracy
        (Fintype.card ι) b₀ cGrid j t (deg j) ∧
      ¬ p ∣ M j ∧
        ∃ S : AddSubgroup ((Fin k → Fin d) → ZMod ((M j)^k)), S.index = M j ∧
          (∀ [NeZero ((M j)^k)] [Fintype S],
            Q484.Stopping.sampledBounds (fun x => ∏ i, h (x i)) (M j) k ((M j)^k) S) ∧
          GridTest k (jetFin ιe) (algebraMap ℚ ℂ) ((periodDiagonal τ U).submatrix ιe ιe)
            A (M j) (deg j) ex t S := by
  have hdim := Fin.pos (ιe.symm (.inl ()))
  obtain ⟨accuracy,ha,run⟩ := mixedGridComparison (deg := deg) B imag himag scale.m_top
    (tendsto_natCast_atTop_atTop.comp scale.D_top) scale.log_R scale.log_D hk hdim p e z hz
    targets data ext flux seed
  refine ⟨accuracy,ha,?_⟩
  intro power E₀ c K₀ C₀ hE hc hz' hC b₀ cGrid hbc
  obtain ⟨t,ht,ready⟩ := run power E₀ c K₀ C₀ hE hc hz' hC (Fintype.card ι) b₀ cGrid hbc
  exact ⟨t,ht, fun ex => ((witness ex t).and_eventually ready).mono fun _ h => h.symm⟩

end Q484.CompareFull


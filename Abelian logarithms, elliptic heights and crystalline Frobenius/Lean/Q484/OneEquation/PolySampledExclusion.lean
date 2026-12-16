import Q484.OneEquation.PolyImageExclusion
namespace Q484.OneEquation
open Q484.CompareFull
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



theorem poly_sampled_exclusion (B : Type) [Field B] [NumberField B] [Algebra B ℂ]
    (imag : B) (himag : imag^2 = -1) {M deg : ℕ → ℕ}
    (scale : PaperScale M deg)
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (z : ℝ) (hz : 41 ≤ z)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (ηWeight : ℝ) (hηWeight : 0 ≤ ηWeight) (c₀ : ℕ) (hc₀ : 0 < c₀)
    (u T A₁ C : ℝ) (hT : 49 ≤ T) (hu : 45 ≤ u) (huz : u+3 ≤ z) :
    ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (power : ℕ) (E₀ c K₀ C₀ : ℝ),
    2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c →
    10*c ≤ z → 0 ≤ C₀ →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (mat : Matrix (Fin d) (Fin d) (MvPolynomial ι B))
      (D₀ : Matrix (Fin d) (Fin d) ℂ) (A : (Fin k → Fin d) → MvPolynomial ι B)
      (w : Fin d → ℂ) (b₀ cGrid : ℝ), b₀+2 ≤ cGrid → ∀ (bound : ℕ),
    (∀ t : ℝ, ∃ᶠ i in atTop, ¬ p ∣ M i ∧
      ∃ S : AddSubgroup ((Fin k → Fin d) → ZMod ((M i)^k)), S.index = M i ∧
        (∀ [NeZero ((M i)^k)] [Fintype S],
          Q484.Stopping.sampledBounds (fun x => ∏ r, w (x r)) (M i) k ((M i)^k) S) ∧
        GridTest k mat (algebraMap B ℂ) D₀ A (M i) (deg i) bound t S) →
    ∃ᶠ i in atTop, ¬ p ∣ M i ∧
      ∃ S : AddSubgroup ((Fin k → Fin d) → ZMod ((M i)^k)), S.index = M i ∧
        (∀ [NeZero ((M i)^k)] [Fintype S],
          Q484.Stopping.sampledBounds (fun x => ∏ r, w (x r)) (M i) k ((M i)^k) S) ∧
        PolyGrid B imag M (fun r => (deg r:ℝ)) k d p e power E₀ z K₀ C₀ ηWeight accuracy
          (Fintype.card ι) b₀ cGrid k c₀ u T A₁ C i (SampleImage k mat D₀ A (M i) bound S) := by
  obtain ⟨accuracy,hpos,run⟩ := polyGridComparison B imag himag scale.m_top
    (tendsto_natCast_atTop_atTop.comp scale.D_top) scale.log_R scale.log_D hk hdim p e z ηWeight hz hηWeight
    targets data ext flux seed k c₀ hc₀ u T A₁ C hT hu huz
  refine ⟨accuracy,hpos,?_⟩
  intro power E₀ c K₀ C₀ hE₀ hc hzc hC₀ ι _ _ mat D₀ A w b₀ cGrid hbc bound witness
  obtain ⟨t,_,est⟩ := run power (1/2) E₀ c K₀ C₀ (by norm_num) hE₀ hc hzc hC₀
    (Fintype.card ι) b₀ cGrid hbc
  have hh := est (b := fun _ => 1) (Eventually.of_forall fun _ => le_rfl) (by simp)
  apply ((witness t).and_eventually hh).mono
  rintro i ⟨⟨hp,S,hindex,cond,test⟩,h⟩
  exact ⟨hp,S,hindex,cond,poly_image_exclusion (imag := imag) test h.1⟩

#print axioms poly_sampled_exclusion
end Q484.OneEquation

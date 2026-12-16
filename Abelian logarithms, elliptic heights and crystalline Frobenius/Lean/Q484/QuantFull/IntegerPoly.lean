import Q484.QuantFull.IntegerLetters
import Q484.QuantFull.MovingPolyByTest
import Q484.QuantFull.ThetaRawGrid
namespace Q484.QuantTheta
open Q484.CompareFull Q484.OnePlaceFull
open Q484.Main Q484.TraceNext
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


variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u₁ : ℕ} {E₁ : ℝ} {l₀ : ι → K}


open scoped Matrix
open Q484.Stopping

theorem integerPolyComparison {seq : QuantitativeInput r u₁ E₁ l₀}
    (hs : seq.SmallValue) (hr : 0 < r)
    {A C₁ β L : ℝ} {b₁ : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b₁) (hC : ScaleBound b₁ u₁ C₁)
    (hsize : 4*(u₁:ℝ) ≤ A*(Real.log 2/40))
    (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < L)
    {stage M q : ℕ → ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p : ℕ}
    (hτ : τ ≠ 0) (hu : U.det ≠ 0)
    (stop : Stopped seq A C₁ τ U v p stage q M)
    (B : Type) [Field B] [NumberField B] [Algebra B ℂ] (imag : B) (himag : imag^2 = -1)
    {d : ℕ} (hk : 2 ≤ Fintype.card ι * r) (hdim : 0 < d) [Fact p.Prime]
    (e : ℕ) (z : ℝ) (hz : 41 ≤ z)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (a : ℕ) (u T A₀ C : ℝ) (hT : 49 ≤ T) (hu₀ : 45 ≤ u) (huz : u+3 ≤ z)
    (ιe : Fin d ≃ Letter ι) (j : ℕ) (hj : j < u₁) :
    let k := Fintype.card ι * r
    let D := fun n => ((⌈stageD β L (seq.powerStage A n (stage n))⌉₊ : ℕ) : ℝ)
    (∀ w : ℕ, w ≤ u₁-j → exponent d k*((1+seq.θ)*(k:ℝ))*w < L) →
    Tendsto (fun n => (seq.rowBits A 4 n j : ℝ) / Real.log (stageD β L (seq.powerStage A n j)))
      atTop (nhds 0) →
    ∃ accuracy : ℝ, 0 < accuracy ∧
    ∀ (power : ℕ) (E₀ c K₀ C₀ : ℝ),
    2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c → 10*c ≤ z → 0 ≤ C₀ →
    ∀ (bound : ℕ) (b cGrid : ℝ), b+2 ≤ cGrid → ∀ᶠ n in atTop, stage n = j →
      let y := seq.powerStage A n
      let F := powerForms k τ U v C₁ (y (u₁-1)) y j
      (∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ F, tensorShear k w l ∈ equationSpace ℂ F) →
      MovingPoly seq B M D d p e power ιe E₀ z K₀ C₀ accuracy bound b cGrid a u T A₀ C n
        (integerTest seq B ιe τ U v A C₁ j n (M n) bound) := by
  intro k D hgap hrow
  obtain ⟨hp,_⟩ := hs.receiver hr hA hb hC hβ hβ' hl stop.range
  have hm := hp.m_top
  have hd : Tendsto D atTop atTop := tendsto_natCast_atTop_atTop.comp hp.D_top
  obtain ⟨accuracy,η,hpos,_,run⟩ := integerLetterComparison hs hr hA hb hC hsize hβ hβ' hl
    hτ hu stop B imag himag hk hdim e (z+1) (z+1) (by linarith) targets data ext flux seed ιe j hj hgap hrow
  refine ⟨accuracy,hpos,?_⟩
  intro power E₀ c K₀ C₀ hE₀ hc hzc hC₀ bound b cGrid hbc
  have letters := run (k*(k*(3*2^k))) power E₀ z c K₀ C₀ (fun i => (gridZ (M i))⁻¹)
    hz hE₀ hc hzc hC₀ (initialGrid hm k) bound (Fintype.card ι) b cGrid hbc
  have expand := Q484.QuantTheta.expandedGridByTest seq.ht imag himag hm hd hp.log_R hp.log_D hk hdim
    (p:=p) (e₁:=e) (power:=power) (E₀:=E₀) (K₀:=K₀) (C₀:=C₀)
    (accuracy:=accuracy) (vcount:=Fintype.card ι) (b₀:=b) (cGrid:=cGrid) (η:=η) hz
  have cond := Q484.QuantTheta.conditionedGridByTest (θ:=seq.θ) (L:=B) hm hd hp.log_R hp.log_D hk hdim
    (p:=p) (e₁:=e) (power:=power) (E₀:=E₀) (K₀:=K₀) (C₀:=C₀)
    (accuracy:=accuracy) (vcount:=Fintype.card ι) (b₀:=b) (cGrid:=cGrid) a (u+1) 46 1 T
    (by norm_num; exact hT) (by linarith) (by linarith) hz
  have raw := Q484.QuantTheta.rawGridByTest (θ:=seq.θ) (L:=B) hm hd hp.log_R hp.log_D hk hdim
    (p:=p) (e₁:=e) (power:=power) (E₀:=E₀) (K₀:=K₀) (C₀:=C₀)
    (accuracy:=accuracy) (vcount:=Fintype.card ι) (b₀:=b) (cGrid:=cGrid) a (u+1) T A₀ C hT (by linarith) (by linarith) hz
  have poly := movingPolyByTest hs hr hA hb hC hβ hβ' hl stop B ιe hk hdim
    (e₁:=e) (power:=power) (E₀:=E₀) (K₀:=K₀) (C₀:=C₀)
    (accuracy:=accuracy) (b₀:=b) (cGrid:=cGrid) a bound u T A₀ C hu₀ huz
  filter_upwards [letters,expand,cond,raw,poly] with n h₁ h₂ h₃ h₄ h₅
  intro hn y F stable
  exact h₅ _ (h₄ _ (h₃ _ (h₂ _ (h₁ hn stable))))

#print axioms integerPolyComparison
end Q484.QuantTheta


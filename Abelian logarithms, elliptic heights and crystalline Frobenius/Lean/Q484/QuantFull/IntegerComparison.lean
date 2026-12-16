import Q484.QuantFull.TestedGrid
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

def integerTest (seq : QuantitativeInput r u₁ E₁ l₀) (B : Type) [Field B] [NumberField B]
    [Algebra B ℂ] {d : ℕ} (e : Fin d ≃ Letter ι) (τ : ℂ) (U : Matrix ι ι ℂ) (v : ι → ℂ)
    (A C : ℝ) (j n m bound : ℕ) :
    let k := Fintype.card ι * r
    AddSubgroup ((Fin k → Fin d) → ZMod (m^k)) → ((Fin k → Fin d) → ℂ) → Prop :=
  let k := Fintype.card ι * r
  let y := seq.powerStage A n
  let F := powerForms k τ U v C (y (u₁-1)) y j
  let V := equationSpace ℚ F ⊓ LinearMap.ker (integralForm ℚ (seq.c n))
  fun group value =>
    ∃ S : AddSubgroup ((Fin k → Letter ι) → ZMod (m^k)),
    ∃ w : ι → ℤ,
      group = S.map (permute (wordEquiv k e) (m^k)).toAddMonoidHom ∧
      FrequencyBudget S ((rationalLattice V).toAddSubgroup.map (reduceIntegral (m^k)))
        (∏ l ∈ primeWindowSet ⌊y j⌋₊, l) ∧
      (∀ i, (w i).natAbs ≤ m^bound) ∧
      let M := periodDiagonal τ U * jetMatrix (fun i => (w i : ℂ))
      value = sampleDirection (gridJets B seq n e) w (fun _ => (M.submatrix e e)ᵀ)

theorem integerComparison {seq : QuantitativeInput r u₁ E₁ l₀}
    (hs : seq.SmallValue) (hr : 0 < r)
    {A C₁ β L : ℝ} {b₁ : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b₁) (hC : ScaleBound b₁ u₁ C₁)
    (hsize : 4*(u₁:ℝ) ≤ A*(Real.log 2/40))
    (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < L)
    {stage M q : ℕ → ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p : ℕ}
    (hτ : τ ≠ 0) (hu : U.det ≠ 0)
    (stop : Stopped seq A C₁ τ U v p stage q M)
    (B : Type) [Field B] [NumberField B] [Algebra B ℂ] (imag : B) (himag : imag^2 = -1)
    {d : ℕ} (hk : 2 ≤ Fintype.card ι * r) (hdim : 0 < d) [Fact p.Prime]
    (e : ℕ) (C E : ℝ) (hE : 0 ≤ E)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (ιe : Fin d ≃ Letter ι) (j : ℕ) (hj : j < u₁) :
    let k := Fintype.card ι * r
    let D := fun n => ((⌈stageD β L (seq.powerStage A n (stage n))⌉₊ : ℕ) : ℝ)
    (∀ w : ℕ, w ≤ u₁-j → exponent d k*((1+seq.θ)*(k:ℝ))*w < L) →
    Tendsto (fun n => (seq.rowBits A 4 n j : ℝ) / Real.log (stageD β L (seq.powerStage A n j)))
      atTop (nhds 0) →
    ∃ accuracy η : ℝ, 0 < accuracy ∧ 0 < η ∧
    ∀ (len power : ℕ) (E₀ z c K₀ C₀ : ℝ) (initial : ℕ → ℝ),
    41 ≤ z → 2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c →
    10*c ≤ z → 0 ≤ C₀ →
    (∀ b : ℝ, initial =o[atTop] (fun i => (auxU k (M i):ℝ)^(-b))) →
    ∀ (bound vcount : ℕ) (b cGrid : ℝ), b+2 ≤ cGrid → ∀ᶠ n in atTop, stage n = j →
      let y := seq.powerStage A n
      let F := powerForms k τ U v C₁ (y (u₁-1)) y j
      (∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ F, tensorShear k w l ∈ equationSpace ℂ F) →
      testedGrid seq B M D k (exponent d k) p e C E accuracy d len power η E₀ z K₀ C₀ initial
        vcount b cGrid n (integerTest seq B ιe τ U v A C₁ j n (M n) bound) := by
  intro k D hgap hrow
  obtain ⟨accuracy,hpos,run⟩ := movingGridComparison hs hr hA hb hC hβ hβ' hl stop B imag himag
    hk hdim e C E hE targets data ext flux seed
  obtain ⟨η,hη,h⟩ := hs.integerLayer hr hdim ιe B hA hsize hb hC hτ hu stop j hj hβ hβ' hl hgap hrow
  refine ⟨accuracy,η,hpos,hη,?_⟩
  intro len power E₀ z c K₀ C₀ initial hz hE₀ hc hzc hC₀ hinit bound vcount b cGrid hbc
  filter_upwards [run len power η E₀ z c K₀ C₀ initial hη hz hE₀ hc hzc hC₀ hinit vcount b cGrid hbc,
    h bound (max (E₀+3) accuracy + 2 + 1)] with n exclude hnear
  intro hjn y F stable
  refine gridByNode seq B M D k (exponent d k) p e C E accuracy d len power η E₀ z K₀ C₀ initial
    vcount b cGrid n _ exclude ?_
  rintro group value ⟨S,w,rfl,hbudget,hw,rfl⟩
  unfold D
  rw [hjn]
  exact (hnear hjn S stable hbudget w hw)

#print axioms integerComparison
end Q484.QuantTheta


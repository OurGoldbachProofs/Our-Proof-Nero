import Q484.QuantFull.IntegerPoly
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

theorem selectedPolyComparison {seq : QuantitativeInput r u₁ E₁ l₀}
    (hs : seq.SmallValue) (hr : 0 < r)
    {A C₁ : ℝ} {b₁ : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b₁) (hC : ScaleBound b₁ u₁ C₁)
    (hsize : 4*(u₁:ℝ) ≤ A*(Real.log 2/40))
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
    (ιe : Fin d ≃ Letter ι) :
    let k := Fintype.card ι * r
    let F := fun n => powerForms k τ U v C₁ (seq.powerStage A n (u₁-1)) (seq.powerStage A n) (stage n)
    ∃ j w : ℕ, j < u₁ ∧ w ≤ u₁-j ∧
    (∃ᶠ n in atTop, stage n = j ∧ Module.finrank ℂ (equationSpace ℂ (F n)) = w) ∧
    ∃ β L : ℝ, 0 < β ∧ β < 1 ∧ 0 < L ∧ L*β < exponent d k ∧
    let D := fun n => ⌈stageD β L (seq.powerStage A n (stage n))⌉₊
    PaperScale M D ∧
    (∀ b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ‖MvPolynomial.aeval l₀ (MvPolynomial.map (algebraMap ℤ ℚ) (seq.f n))‖ ≤
        (2:ℝ)^(-40*((M n:ℝ)*(D n:ℝ)^b))) ∧
    ∃ accuracy : ℝ, 0 < accuracy ∧
    ∀ (power : ℕ) (E₀ c K₀ C₀ : ℝ),
    2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c → 10*c ≤ z → 0 ≤ C₀ →
    ∀ (bound : ℕ) (b cGrid : ℝ), b+2 ≤ cGrid → ∀ᶠ n in atTop, stage n = j →
      (∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ (F n), tensorShear k w l ∈ equationSpace ℂ (F n)) →
      MovingPoly seq B M (fun i => (D i:ℝ)) d p e power ιe E₀ z K₀ C₀ accuracy bound b cGrid a u T A₀ C n
        (integerTest seq B ιe τ U v A C₁ j n (M n) bound) := by
  intro k F
  have hf : ∃ᶠ n in atTop, ∃ t : Fin u₁ × Fin (u₁+1),
      stage n = t.1.val ∧ Module.finrank ℂ (equationSpace ℂ (F n)) = t.2.val := by
    apply Eventually.frequently
    unfold Stopped at stop
    filter_upwards [stop] with n h
    exact ⟨(⟨stage n,h.1⟩,⟨_,Nat.lt_succ_of_le (h.2.2.1.trans (Nat.sub_le _ _))⟩),rfl,rfl⟩
  obtain ⟨⟨j,w⟩,hi⟩ := Filter.frequently_exists.mp hf
  have rank : ∀ᶠ n in atTop, Module.finrank ℂ (equationSpace ℂ (F n)) ≤ u₁-stage n :=
    stop.mono fun _ h => h.2.2.1
  obtain ⟨n,hn,hw⟩ := (hi.and_eventually rank).exists
  rw [hn.1,hn.2] at hw
  have ha : 0 < exponent d k := by unfold exponent; positivity
  obtain ⟨β,L,hβ,hβ',hl,hg,gap,_,row,_⟩ := seq.layer_parameters hr ha hA j.val j.isLt
  obtain ⟨scale,receive⟩ := hs.receiver hr hA hb hC hβ hβ' hl stop.range
  obtain ⟨accuracy,hpos,run⟩ := integerPolyComparison hs hr hA hb hC hsize hβ hβ' hl hτ hu stop
    B imag himag hk hdim e z hz targets data ext flux seed a u T A₀ C hT hu₀ huz ιe j.val j.isLt gap row
  refine ⟨j.val,w.val,j.isLt,hw,hi,β,L,hβ,hβ',hl,hg,scale,fun b hb' =>
    (receive b hb').mono fun _ h => h.2.1,accuracy,hpos,?_⟩
  intro power E₀ c K₀ C₀ hE₀ hc hzc hC₀ bound b cGrid hbc
  filter_upwards [run power E₀ c K₀ C₀ hE₀ hc hzc hC₀ bound b cGrid hbc] with i hi'
  intro hstage stable
  apply hi' hstage
  unfold F at stable
  rw [hstage] at stable
  exact stable

#print axioms selectedPolyComparison
end Q484.QuantTheta


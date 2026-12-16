import Q484.Criterion.WholeReceivingObstruction

namespace Q484.Mixed
open Q484.Division
set_option maxRecDepth 5000
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping Real
open scoped Classical
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

/-- Convert the Cartesian jet output into the node exclusion used in SelectedComparison. -/
theorem whole_trace_exclusion {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K]
    {k m D : ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {f : MvPolynomial ι ℚ} {a : ι → ℤ}
    {fp : K} {W : Submodule ℂ (PowerSpace ι k)} {Φ : PowerSpace ι k →L[ℂ] ℂ}
    (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (hexclude : ∀ (n : ℕ) (nodes : Fin n → ι → ℂ) (weight : Option (Fin n) → ℂ),
      (∀ i, ‖nodes i‖ ≤ (m:ℝ)^D) → (∀ i, ‖weight i‖ ≤ (m:ℝ)^D) →
      ¬ Nonempty (TraceData fp W Φ weight
        (fun i => aeval (Option.elim i (fun l => (a l : ℂ)) nodes) f)
        (fun i => sample k τ U (Option.elim i (fun l => (a l : ℂ)) nodes)) none
        ((2:ℝ)^(m^4))⁻¹)) :
    ¬ ∃ L : ℕ, 0 < L ∧ L ≤ m^D ∧
      Nonempty (TraceData fp W Φ (fun _ : Option (ι → Fin L) => 1)
        (fun i => aeval (Q484.Criterion.gridPoint a i) f) (gridJet k τ U f a) none
        ((2:ℝ)^(m^4))⁻¹) := by
  rintro ⟨L,hL,hl,⟨T⟩⟩
  let e := Fintype.equivFin (ι → Fin L)
  let nodes := fun i => Q484.Criterion.gridPoint a (some (e.symm i))
  let z := fun i => Option.elim i (fun l => (a l : ℂ)) nodes
  have hb : (L : ℝ) ≤ (m : ℝ)^D := by exact_mod_cast hl
  refine hexclude _ nodes (fun _ => 1) ?_ ?_ ?_
  · intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (m:ℝ)^D)).mpr
    intro l
    change ‖((e.symm i l).val : ℂ)‖ ≤ _
    rw [Complex.norm_natCast]
    refine le_trans ?_ hb
    exact_mod_cast (e.symm i l).isLt.le
  · intro i
    rw [norm_one]
    exact (show (1 : ℝ) ≤ L by exact_mod_cast hL).trans hb
  · refine ⟨T.transport (fun _ => 1) (fun i => aeval (z i) f)
      (fun i => sample k τ U (z i)) none (Option.map e) ?_⟩
    intro i
    have hz : z (Option.map e i) = Q484.Criterion.gridPoint a i := by
      cases i <;> simp [z, nodes, Q484.Criterion.gridPoint]
    have hzero : gridJet k τ U f a (none : Option (ι → Fin L)) = 0 := by
      simp only [gridJet, jet_sample_transport]
      simp [Q484.Criterion.gridPoint, div_self ha]
    rw [transformedSample, transformedSample, hzero, smul_zero, sub_zero, one_smul,
      one_smul, hz]
    exact jet_sample_transport _ _ _ _ _ _ _


set_option maxHeartbeats 8000000 in
theorem whole_trace_obstruction {F I V : Type} {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    [NeZero N] [Nonempty (sliceData H m₀ N s₀)]
    (bits U M r T₀ t d : ℕ) (B₀ y m prec height : ℝ) (J : Ideal (𝓞 F))
    (Z : Fin (m₀*s₀) × Bool → ℤ → Matrix I I F)
    (shift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I (MvPolynomial V F))
    (corr lift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I F)
    [Nonempty V] {P : Type} [Field P] [CharZero P] {k : ℕ}
    (period : ℂ) (periods : Matrix V V ℂ) (anchor : V → ℤ)
    (test : MvPolynomial V ℚ) (point : V → P)
    (Φ : PowerSpace V k →L[ℂ] ℂ) (S : Set ((Fin k → Letter V) → ℤ))
    (primes : Finset ℕ) (aux exponent : ℕ)
    (ha : aeval (fun i => (anchor i : ℂ)) test ≠ 0)
    (hnodes : t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1 ≤ sampledIndex S primes aux ^ exponent)
    (hexclude : ∀ (n : ℕ) (nodes : Fin n → V → ℂ) (weight : Option (Fin n) → ℂ),
      (∀ i, ‖nodes i‖ ≤ (sampledIndex S primes aux : ℝ)^exponent) →
      (∀ i, ‖weight i‖ ≤ (sampledIndex S primes aux : ℝ)^exponent) →
      ¬ Nonempty (TraceData (aeval point test) (equationSpace ℂ S) Φ weight
        (fun i => aeval (Option.elim i (fun l => (anchor l : ℂ)) nodes) test)
        (fun i => sample k period periods (Option.elim i (fun l => (anchor l : ℂ)) nodes)) none
        ((2:ℝ)^((sampledIndex S primes aux)^4))⁻¹))
    (hyp : WholeReceivingGoal (H := H) (N := N) (m₀ := m₀) (s₀ := s₀) (L := L)
        period periods anchor test point Φ S primes aux exponent p place
        bits U M r T₀ t d B₀ y m prec height J Z shift corr lift) :
    WholeReceivingObstruction (H := H) (N := N) (m₀ := m₀) (s₀ := s₀) (L := L) p place
        bits U M r T₀ t d B₀ y m prec height J Z shift corr lift := by
  unfold WholeReceivingGoal at hyp
  unfold WholeReceivingObstruction
  intro s K grid
  obtain ⟨u,w,c₀,out,input,G,hG,hlog,hcR,hu,hw,hc,ho,hi,hAllPlaces,h⟩ := hyp
  refine ⟨u,w,c₀,out,input,G,hG,hlog,hcR,hu,hw,hc,ho,hi,hAllPlaces,?_⟩
  intro B ε ops op poly endpoint term nodes A target Node T hm_bits q gain small budget htpos scale radius β γ η cost hscale hrad hbase hcost hbud
    model err hd0 hd1 coord sampleMatrix X Y₁ good bound valid models
  intro gridSize images₀ validBound err₀ roundBits hround hq
    Γ Rep Core iΓ level family hdU htlo hthi diag atg stationC stationH saving hC hH hcl hg hdim hgap
    tol Dhalf hD hq' htol₀ hsmall₀ ir dr ic dc copies rankWidth repeatFactor hrep
    digits entryBound hentry hw₁ hw' modelCap hmc hmce hmcd Terms Entry steps ι Low Allowed Paths widthDim Endpt degree pathCount mass loss instTerms
    blocks change right left hc₀ hchange hchangeNorm hright hleft hmatrix hprecision
    b₀ cardBits hcardBits hdigits hterms lower tree extn wires hcard haux hrank
    htail herr htol hsmall
  apply whole_trace_exclusion (m := sampledIndex S primes aux) (D := exponent) (U := periods) (τ := period) ha hexclude
  exact h hm_bits q gain small budget htpos scale radius β γ η cost
    hscale hrad hbase hcost hbud model err hd0 hd1 models hnodes
    roundBits hround hq (Rep := Rep) (Core := Core) family hdU htlo hthi diag atg stationC stationH
    saving hC hH hcl hg hdim hgap tol Dhalf hD hq' htol₀ hsmall₀ copies rankWidth repeatFactor
    hrep digits entryBound hentry hw₁ hw' modelCap hmc hmce hmcd blocks change right left hc₀ hchange hchangeNorm
    hright hleft hmatrix hprecision b₀ cardBits hcardBits hdigits hterms lower tree extn wires
    hcard haux hrank htail herr htol hsmall


end Q484.Mixed



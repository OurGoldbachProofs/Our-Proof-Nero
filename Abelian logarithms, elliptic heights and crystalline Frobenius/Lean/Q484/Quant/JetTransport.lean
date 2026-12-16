import Q484.Criterion.SelectedJets
import Q484.Quant.Exclusion

namespace Q484.Quant
open Filter Q484.Main Q484.Readout Q484.Stopping Q484.Criterion MvPolynomial

variable {ι K : Type} [Fintype ι] [DecidableEq ι]

/-- Relabelling the complex grid changes no arithmetic entry. -/
theorem traceCongruences_transport {E I L K : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Field K] {fp : K} {W : Submodule ℂ E} {Φ : E →L[ℂ] ℂ}
    {d f : I → ℂ} {Z : I → E} {a : I} {radius : ℝ}
    (T : TraceData fp W Φ d f Z a radius)
    (c g : L → ℂ) (X : L → E) (b : L) (e : I → L)
    (he : ∀ i, transformedSample d f Z a i = transformedSample c g X b (e i)) :
    TraceCongruences (T.transport c g X b e he) ↔ TraceCongruences T := Iff.rfl

/-- One Cartesian level, with arbitrary polynomial, anchor and trace radius. -/
theorem gridJet_transport [Field K] {fp : K} {k L m D : ℕ} {τ : ℂ}
    {U : Matrix ι ι ℂ} {f : MvPolynomial ι ℚ} {a : ι → ℤ}
    {W : Submodule ℂ (PowerSpace ι k)} {Φ : PowerSpace ι k →L[ℂ] ℂ}
    {radius : ℝ} (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (hL : 0 < L) (hl : L ≤ m^D)
    (T : TraceData fp W Φ (fun _ : Option (ι → Fin L) => 1)
      (fun i => aeval (gridPoint a i) f) (gridJet k τ U f a) none radius)
    (hc : TraceCongruences T) :
    ∃ (count : ℕ) (nodes : Fin count → ι → ℂ) (d : Option (Fin count) → ℂ),
      (∀ i, ‖nodes i‖ ≤ (m:ℝ)^D) ∧ (∀ i, ‖d i‖ ≤ (m:ℝ)^D) ∧
      ∃ T' : TraceData fp W Φ d
        (fun i => aeval (Option.elim i (fun l => (a l : ℂ)) nodes) f)
        (fun i => sample k τ U (Option.elim i (fun l => (a l : ℂ)) nodes)) none radius,
        TraceCongruences T' := by
  classical
  let e := Fintype.equivFin (ι → Fin L)
  let nodes := fun i => gridPoint a (some (e.symm i))
  let z := fun i => Option.elim i (fun l => (a l : ℂ)) nodes
  have hb : (L : ℝ) ≤ (m : ℝ)^D := by exact_mod_cast hl
  refine ⟨_, nodes, fun _ => 1, ?_, ?_, ?_⟩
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
  · have he : ∀ i : Option (ι → Fin L),
        transformedSample (fun _ => 1) (fun j => aeval (gridPoint a j) f)
          (gridJet k τ U f a) none i =
        transformedSample (fun _ => 1) (fun j => aeval (z j) f)
          (fun j => sample k τ U (z j)) none (Option.map e i) := by
      intro i
      have hz : z (Option.map e i) = gridPoint a i := by
        cases i <;> simp [z, nodes, gridPoint]
      have hzero : gridJet k τ U f a (none : Option (ι → Fin L)) = 0 := by
        simp only [gridJet, jet_sample_transport]
        simp [gridPoint, div_self ha]
      rw [transformedSample, transformedSample, hzero, smul_zero, sub_zero, one_smul,
        one_smul, hz]
      exact jet_sample_transport _ _ _ _ _ _ _
    exact ⟨T.transport _ _ _ _ (Option.map e) he,
      (traceCongruences_transport T _ _ _ _ (Option.map e) he).mpr hc⟩

variable [NormedField K] [CharZero K] {r u : ℕ} {E : ℝ} {z : ι → K}

theorem QuantitativeInput.jet_exclusion (x : QuantitativeInput r u E z)
    {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix ι ι ℂ) (hu : U.det ≠ 0)
    (b : ι → ℂ) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2*n →
    ∀ j, coeffHeight (x.f j) ≤ (m:ℝ)^D →
    ∀ W : Submodule ℂ (PowerSpace ι (Fintype.card ι * r)),
    (∀ v : ι → ℂ, ∀ y ∈ W, tensorShear (Fintype.card ι * r) v y ∈ W) →
    Metric.infDist (sample (Fintype.card ι * r) τ U b) (W : Set _) ≤ ((2:ℝ)^(n^5))⁻¹ →
    ∀ L : ℕ, 0 < L → L ≤ m^D →
    ∀ T : TraceData (aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f j))) W (x.form j)
      (fun _ : Option (ι → Fin L) => 1)
      (fun i => aeval (gridPoint (x.a j) i) (MvPolynomial.map (algebraMap ℤ ℚ) (x.f j)))
      (gridJet (Fintype.card ι * r) τ U (MvPolynomial.map (algebraMap ℤ ℚ) (x.f j)) (x.a j))
      none ((2:ℝ)^(m^4))⁻¹, ¬ TraceCongruences T := by
  filter_upwards [x.exclusion hτ U hu b D] with n hn
  intro m hl hm j hH W hs hclose L hL hbound T hc
  have ha : aeval (fun i => (x.a j i : ℂ))
      (MvPolynomial.map (algebraMap ℤ ℚ) (x.f j)) ≠ 0 := by
    rw [rationalEvalAnchor]
    exact_mod_cast x.hne j
  obtain ⟨count, nodes, d, hnodes, hd, T', hc'⟩ := gridJet_transport ha hL hbound T hc
  exact hn m hl hm j hH W hs hclose count nodes d hnodes hd T' hc'

end Q484.Quant

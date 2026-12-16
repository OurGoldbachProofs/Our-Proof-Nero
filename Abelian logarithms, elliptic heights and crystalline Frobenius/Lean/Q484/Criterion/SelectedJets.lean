import Q484.Criterion.TraceTransport
import Q484.Main.SelectedGrid
import Q484.Readout.JetSample

namespace Q484.Criterion
open Filter MvPolynomial Q484.Main Q484.Readout Q484.Stopping Q484.Scales Module
open scoped Classical
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K]

noncomputable def gridPoint (a : ι → ℤ) {L : ℕ} (x : Option (ι → Fin L)) : ι → ℂ :=
  Option.elim x (fun l => (a l : ℂ)) (fun t l => ((t l).val : ℂ))

noncomputable def gridJet (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ)
    (f : MvPolynomial ι ℚ) (a : ι → ℤ) {L : ℕ} (x : Option (ι → Fin L)) :
    PowerSpace ι k :=
  let z := gridPoint a x
  let b := fun i => (a i : ℂ)
  tensorAction k (periodDiagonal τ U * jetMatrix z)
    (polyH k (pureCoordinates k) (jetMatrix z) (jetMatrix b)
      (jetDirection ι ℂ) (aeval z f) (aeval b f))

/-- The very same Cartesian nodes are used in the transformed coupling
and the trace test. The stopped space and index are fixed by SelectedAt. -/
theorem selected_grid_jets {k : ℕ} {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ}
    (hU : IsUnit U.det) (v : ι → ℂ) (f : MvPolynomial ι ℚ) (a : ι → ℤ)
    (fp : K) (Φ : PowerSpace ι (k+1) →L[ℂ] ℂ)
    (hne : Φ (sample (k+1) τ U (fun i => (a i : ℂ))) ≠ 0)
    (ha : aeval (fun i => (a i : ℂ)) f ≠ 0) (D : ℕ)
    {p b d : ℕ} {j q : ℕ → ℕ}
    (hN : Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop)
    (h : ∀ᶠ r in atTop, SelectedAt (k+1) τ U v p b d r (j r) (q r)) :
    let F := fun r => stageSystem (k+1) τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let W := fun r => equationSpace ℂ (F r)
    (∀ᶠ r in atTop, ∀ z ∈ W r, ∀ x : ι → ℂ, tensorShear (k+1) x z ∈ W r) →
    (∀ᶠ r in atTop, SelectedAt (k+1) τ U v p b d r (j r) (q r) →
      (∀ z ∈ W r, ∀ x : ι → ℂ, tensorShear (k+1) x z ∈ W r) →
      2 ≤ finrank ℂ (W r) →
      let m := sampledIndex (F r) (P r) (q r)
      ∃ L : ℕ, 0 < L ∧ L ≤ m^D ∧
      Nonempty (TraceData fp (W r) Φ (fun _ : Option (ι → Fin L) => 1)
        (fun i => aeval (gridPoint a i) f) (gridJet (k+1) τ U f a) none
        ((2:ℝ)^(m^4))⁻¹)) →
    Nonempty (GridLevel (k+1) τ U v f a fp Φ) := by
  intro F P W stable trace
  refine selected_grid hτ hU v f a fp Φ hne D hN h stable ?_
  filter_upwards [h, stable, trace] with r hr hs ht
  intro hdim
  let m := sampledIndex (F r) (P r) (q r)
  obtain ⟨L,hL,hl,⟨T⟩⟩ := ht hr hs hdim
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
  · refine ⟨T.transport (fun _ => 1) (fun i => aeval (z i) f)
      (fun i => sample (k+1) τ U (z i)) none (Option.map e) ?_⟩
    intro i
    have hz : z (Option.map e i) = gridPoint a i := by
      cases i <;> simp [z, nodes, gridPoint]
    have hzero : gridJet (k+1) τ U f a (none : Option (ι → Fin L)) = 0 := by
      simp only [gridJet, jet_sample_transport]
      simp [gridPoint, div_self ha]
    rw [transformedSample, transformedSample, hzero, smul_zero, sub_zero, one_smul,
      one_smul, hz]
    exact jet_sample_transport _ _ _ _ _ _ _

end Q484.Criterion

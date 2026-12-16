import Q484.Main.SelectedSequence
import Q484.Main.Dimension
import Q484.Main.StoppingGrid

namespace Q484.Main
open Filter MvPolynomial Q484.Readout Q484.Criterion Q484.Stopping Q484.Scales Module
open scoped Classical
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K]

theorem selected_moduli {k : ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ}
    {p b d : ℕ} (hb : 0 < b) {j q : ℕ → ℕ}
    (h : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r)) :
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let N := fun r => (sampledIndex (F r) (P r) (q r)) ^ k
    Tendsto (fun r => window b r (j r)) atTop atTop ∧
      ∀ᶠ r in atTop, 0 < N r ∧ ∀ l : ↥(P r), l.val ∣ N r := by
  intro F P N
  constructor
  · refine tendsto_atTop.mpr fun n => ?_
    exact along_stages (h.mono fun _ hh => hh.stage) (P := fun r i => n ≤ window b r i)
      (fun i _ => (window_top hb i).eventually (eventually_ge_atTop n))
  · filter_upwards [h] with r hr
    obtain ⟨_,_,_,_,_,hN,_,hd,_⟩ := hr.sampling
    exact ⟨hN,hd⟩

/-- The trace uses precisely the index fixed before choosing complements. -/
theorem selected_grid {k : ℕ} {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ}
    (hU : IsUnit U.det) (v : ι → ℂ) (f : MvPolynomial ι ℚ) (a : ι → ℤ)
    (fp : K) (Φ : PowerSpace ι (k+1) →L[ℂ] ℂ)
    (hne : Φ (sample (k+1) τ U (fun i => (a i : ℂ))) ≠ 0) (D : ℕ)
    {p b d : ℕ} {j q : ℕ → ℕ}
    (hN : Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop)
    (h : ∀ᶠ r in atTop, SelectedAt (k+1) τ U v p b d r (j r) (q r)) :
    let F := fun r => stageSystem (k+1) τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let W := fun r => equationSpace ℂ (F r)
    (∀ᶠ r in atTop, ∀ z ∈ W r, ∀ x : ι → ℂ, tensorShear (k+1) x z ∈ W r) →
    (∀ᶠ r in atTop, 2 ≤ finrank ℂ (W r) →
      let m := sampledIndex (F r) (P r) (q r)
      ∃ (count : ℕ) (nodes : Fin count → ι → ℂ) (c : Option (Fin count) → ℂ),
      (∀ i, ‖nodes i‖ ≤ (m:ℝ)^D) ∧ (∀ i, ‖c i‖ ≤ (m:ℝ)^D) ∧
      Nonempty (TraceData fp (W r) Φ c
        (fun i => aeval (Option.elim i (fun l => (a l : ℂ)) nodes) f)
        (fun i => sample (k+1) τ U (Option.elim i (fun l => (a l : ℂ)) nodes)) none
        ((2:ℝ)^(m^4))⁻¹)) →
    Nonempty (GridLevel (k+1) τ U v f a fp Φ) := by
  intro F P W stable trace
  have hdim := hN.eventually (eventually_two_samples hτ hU v k
    (show (0 : ι → ℂ) ≠ 1 from zero_ne_one))
  have hg := hN.eventually (eventually_grid τ U v f a fp Φ hne D)
  obtain ⟨r, hs, hr, ht, htwo, hgrid⟩ :=
    (stable.and (h.and (trace.and (hdim.and hg)))).exists
  have inv : ∀ w : ι → ℂ, ∀ x ∈ W r, tensorShear (k+1) w x ∈ W r :=
    fun w x hx => hs x hx w
  obtain ⟨_,_,_,hl,hu,_⟩ := hr.sampling
  obtain ⟨count, nodes, c, hnodes, hc, ⟨T⟩⟩ := ht (htwo _ inv hr.close)
  exact hgrid _ hl hu _ inv hr.close count nodes c hnodes hc T

end Q484.Main


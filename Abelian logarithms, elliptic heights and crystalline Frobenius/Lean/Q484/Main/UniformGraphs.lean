import Q484.Main.ExcludeGrid
import Q484.Scales.SelectedPaper

namespace Q484.Main
open Q484.Readout Q484.Criterion Q484.Stopping Q484.Upper Q484.Scales
open Module MvPolynomial Filter Asymptotics
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- Condition numbers for the actual sampling group and the index
of its relabellings hold for every graph simultaneously. No choice
here depends on the later polynomial grid size. -/
theorem uniform_graphs {k : ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ}
    {p b d : ℕ} {j q : ℕ → ℕ} (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r)) :
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let m := fun r => sampledIndex (F r) (P r) (q r)
    let N := fun r => m r ^ k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ᶠ r in atTop,
      OperatorConditioned (fun _ : Fin k => (Sum.inl () : Letter ι))
        (sample k τ U v) (F r) (P r) p k (q r) ∧
      0 < N r ∧ ∃ (hq : q r ∣ N r) (hd : ∀ l : ↥(P r), l.val ∣ N r),
      ∀ (B : ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord ι k → ZMod l.val))
        (hB : ∀ l : ↥(P r), IsCompl (W r l) (B l))
        (z : ∀ l : ↥(P r), B l →ₗ[ZMod l.val] W r l),
        let S := samplingSubgroup (fun _ : Fin k => (Sum.inl () : Letter ι))
          (P r) hq hd (fun l => pulledGraph (hB l) (z l))
        S.index = m r ∧ ¬ p ∣ m r ∧ ∀ [NeZero (N r)] [Fintype S],
          sampledBounds (sample k τ U v) (m r) k (N r) S ∧
          ∀ (g : CoordinateAut (TensorWord ι k) (N r)) (V : Submodule ℚ (TensorWord ι k → ℚ)),
            finrank ℚ V < finrank ℚ (equationSpace ℚ (F r)) →
            FrequencyBudget (S.map g.toAddEquiv.toAddMonoidHom)
              ((rationalLattice V).toAddSubgroup.map (reduceIntegral (N r))) (degree b r (j r)) := by
  intro F P m N W
  filter_upwards [hs,selected_smaller_budget hb hs] with r hr hbudget
  obtain ⟨hpos,hq,hd,hfreq⟩ := hbudget
  obtain ⟨_,_,_,_,_,_,_,_,hop⟩ := hr.sampling
  refine ⟨operator_conditioned_of hr.sampling,hpos,hq,hd,?_⟩
  intro B hB z S
  obtain ⟨hi,hp,hinv⟩ := hop (fun l => pulledGraph (hB l) (z l))
    (fun l => pulledGraph_complement (hB l) (z l))
  refine ⟨hi,hp,?_⟩
  intro nz ft
  refine ⟨@hinv nz ft,?_⟩
  intro g V hV
  exact hfreq (CoordinateAut (TensorWord ι k) (N r)) B hB (MonoidHom.id _) g z V hV

end Q484.Main

import Q484.Main.SectionDimension
import Q484.Criterion.StoppedJetFrequency
import Q484.Scales.Paper

namespace Q484.Main
open Q484.Readout Q484.Criterion Q484.Stopping Q484.Upper Q484.Scales
open Module MvPolynomial Filter Asymptotics
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- The subgroup, section and integral basis are fixed before the grid
node and the relabelling. The index estimate holds even when the
relabelling depends on both the place and the node. -/
theorem four_tests {k : ℕ} (hk : 0 < k) {τ : ℂ} (hτ : τ ≠ 0)
    {U : Matrix ι ι ℂ} (hU : U.det ≠ 0) (v : ι → ℂ)
    (f : MvPolynomial ι ℚ) (a : ι → ℤ)
    (c : (Fin k → Letter ι) → ℚ) (scalar : ℂ) (hc : scalar ≠ 0)
    (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (read : ∀ x, continuousRationalFunctional ℂ c (sample k τ U x) = scalar * aeval x f)
    (D : ℕ) {p b d : ℕ} (hb : 0 < b) (hd : d = Fintype.card (Fin k → Letter ι))
    {j q : ℕ → ℕ}
    (hN : Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop)
    (h : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r)) :
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let m := fun r => sampledIndex (F r) (P r) (q r)
    (∀ᶠ r in atTop, ∀ z ∈ equationSpace ℂ (F r), ∀ x : ι → ℂ,
      tensorShear k x z ∈ equationSpace ℂ (F r)) →
    PaperScale m (fun r => degree b r (j r)) ∧
    ((fun r => Real.log ((2:ℝ)^Scales.count b r (j r))) =o[atTop]
      (fun r => Real.log (degree b r (j r) : ℝ))) ∧
    ∀ᶠ r in atTop,
      let V := equationSpace ℚ (F r) ⊓ LinearMap.ker (rationalFunctional ℚ c)
      let N := m r ^ k
      0 < finrank ℚ V ∧ finrank ℚ V + 1 = finrank ℤ (integralSolutions (F r)) ∧
      HasJetBasis τ U f a V (Scales.count b r (j r)) (m r) D ∧
      0 < N ∧ ¬p ∣ m r ∧
      ∀ [NeZero N], ∃ S : AddSubgroup (TensorWord ι k → ZMod N),
        S.index = m r ∧
        (∀ [Fintype S], sampledBounds (sample k τ U v) (m r) k N S) ∧
        ∀ g : CoordinateAut (TensorWord ι k) N,
          FrequencyBudget (S.map g.toAddEquiv.toAddMonoidHom)
            ((rationalLattice V).toAddSubgroup.map (reduceIntegral N)) (degree b r (j r)) := by
  intro F P m stable
  obtain ⟨scales,height⟩ := selected_scales hb h
  refine ⟨scales,height,?_⟩
  have two := selected_dimension hk hτ hU hN h stable
  have jet := stopped_jet_frequency hτ U v f a c scalar hc ha read D hb hd hN h stable
  filter_upwards [two,jet,h] with r htwo hj hs
  intro V N
  obtain ⟨⟨hpos,hq,hdv,hbudget⟩,hrank,hbasis⟩ := hj
  obtain ⟨hV,heq⟩ := positive_section (F r) (rationalFunctional ℚ c) htwo hrank
  choose B hB using fun l : ↥(P r) =>
    Submodule.exists_isCompl (reducedEquationLattice l.val (F r))
  let z : ∀ l : ↥(P r), B l →ₗ[ZMod l.val] reducedEquationLattice l.val (F r) := fun _ => 0
  obtain ⟨_,_,_,_,_,_,_,_,hall⟩ := hs.sampling
  obtain ⟨hi,hp,hbound⟩ := hall (fun l => pulledGraph (hB l) (z l))
    (fun l => pulledGraph_complement (hB l) (z l))
  refine ⟨hV,heq,hbasis,hpos,hp,?_⟩
  intro _
  refine ⟨_,hi,fun [_] => hbound,?_⟩
  intro g
  exact hbudget (CoordinateAut (TensorWord ι k) N) B hB (MonoidHom.id _) g z

end Q484.Main


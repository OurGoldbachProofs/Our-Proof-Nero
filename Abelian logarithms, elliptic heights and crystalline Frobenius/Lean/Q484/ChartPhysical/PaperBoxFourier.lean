import Q484.ChartPhysical.SignedFourier

namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.FourierCut Q484.Readout Q484.Main Q484.Upper
open scoped Classical Fin.CommRing
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

variable {n N J L H bits : ℕ} [NeZero N] {F : Type} [Field F]
local notation "d" => Fintype.card (Fin 1 × Letter (Fin n))
local notation "G" => Multiplicative (FullGrid (Fin n) N)

theorem paperBoxFourier (τ : F →+* ℂ) (perm : Equiv.Perm (FullGrid (Fin n) N))
    (chart cut : Finset (FullGrid (Fin n) N))
    {keep : FullGrid (Fin n) N → Prop} {Ω : Set (Fin d → ℝ)} {η : ℝ}
    {v : Fin d → Fin d → ℂ} {f : (Fin d → ℂ) → ℂ}
    {Z : Matrix (JetIndex d J × FullGrid (Fin n) N) (JetIndex d J × FullGrid (Fin n) N) F}
    {a : FullGrid (Fin n) N → (Fin d → ℕ) → F}
    (hsep : ∀ x ∉ cut, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N x)) Ωᶜ)
    (hkeep : ∀ x ∉ chart, keep x)
    (hgood : ∀ x, keep x →
      3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N (perm x))) Ωᶜ →
      ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        τ (a x i) = holoMultiDeriv v i f
          (fun j => (Q484.FourierCut.gridPoint (flattenOne n N (perm x)) j : ℂ)) /
            ∏ j, ((i j).factorial : ℂ))
    (hZ : Z = shiftedJet (jetIndices d J) (globalJetOrder (FullGrid (Fin n) N) d J) 1 a)
    (hr : retainedJets Ω η L H bits J v f) :
    let point := fun g : G => Q484.FourierCut.gridPoint (flattenOne n N (perm g.toAdd))
    let raw : Matrix (JetIndex d J × G) (JetIndex d J × G) F := Z
    ∃ c : (Fin d → ℤ) → ℂ, (∀ u, ‖c u‖ ≤ (2:ℝ)^H) ∧
    ∃ D E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      raw.map τ = shiftedJet (jetIndices d J) (globalJetOrder G d J) (Equiv.refl G)
        (gridFourier L (fun g u => c u * realPhase (point g) u)
          (complexSymbol v axisFrequency)) + D + E ∧
      D.rank ≤ (chart.card + cut.card) * (jetIndices d J).card ∧
      ∀ i j, ‖E i j‖ ≤ (1/2:ℝ)^bits := by
  subst Z
  intro point raw
  let bad := Q484.Upper.boxBad chart (Equiv.refl _) ∪ Q484.Upper.boxBad cut perm
  have hb : bad.card ≤ chart.card + cut.card := by
    refine (Finset.card_union_le _ _).trans ?_
    simp only [Q484.Upper.boxBad, Finset.card_map, le_refl]
  have hp : ∀ g ∉ bad, 3 * η ≤ Metric.infDist (point g) Ωᶜ := by
    intro g hg
    exact hsep _ (fun h => hg (Finset.mem_union_right _ ((boxBad_iff cut perm g).mpr h)))
  have hk : ∀ g ∉ bad, keep g.toAdd := by
    intro g hg
    exact hkeep _ (fun h => hg (Finset.mem_union_left _ ((boxBad_iff chart (Equiv.refl _) g).mpr h)))
  have hj : ∀ k ∈ jetIndices d J, (∑ i, k i) ≤ J :=
    fun k h => ((mem_jetIndices d J k).mp h).le
  have hz : ∀ u ∈ retainedModes d L, (∑ i, ‖complexSymbol v axisFrequency u i‖) ≤
      ∑ w ∈ retainedModes d L, ∑ i, ‖complexSymbol v axisFrequency w i‖ :=
    fun _ hu => Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hu
  obtain ⟨c,hc,D,E,he,hD,hE,_⟩ := fourierApprox_retained (jetIndices d J) hj
    (globalJetOrder G d J) (Equiv.refl G) bad hb τ (fun g => a g.toAdd) point v f hr hp
    (fun g hg => hgood g.toAdd (hk g hg) (hp g hg)) hz
  exact ⟨c,hc,D,E,he,hD,hE⟩

#print axioms paperBoxFourier
end Q484.ChartPhysical

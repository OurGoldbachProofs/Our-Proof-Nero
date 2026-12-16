import Q484.Smooth.FourierSingle
import Q484.Readout.NodeCenters
import Q484.Upper.BoxBad

namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.FourierCut Q484.Readout Q484.Main Q484.Upper
open scoped Classical Fin.CommRing
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {n N : ℕ} [NeZero N] {F : Type} [Field F]

def SignedApprox (τ : F →+* ℂ) (m L H bits J : ℕ) (K : ℝ)
    (p : Equiv.Perm (Fin n → ZMod N)) (bad : Finset (FullGrid (Fin n) N))
    (v : Fin (Fintype.card (Fin 1 × Letter (Fin n))) → Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℂ)
    (Z : Matrix (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) J × (Multiplicative (FullGrid (Fin n) N))) (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) J × (Multiplicative (FullGrid (Fin n) N))) F) : Prop :=
  let point := fun g : (Multiplicative (FullGrid (Fin n) N)) => Q484.FourierCut.gridPoint (flattenOne n N (nodeCenterPerm p g.toAdd))
  ∃ c : (Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℤ) → ℂ,
    (∀ u, ‖c u‖ ≤ (2:ℝ)^H) ∧
    (∑ u ∈ retainedModes (Fintype.card (Fin 1 × Letter (Fin n))) L, ‖c u‖) ≤ (2 * (m:ℝ)^2 + 1)^(Fintype.card (Fin 1 × Letter (Fin n))) * 2^H ∧
    let A := shiftedJet (jetIndices (Fintype.card (Fin 1 × Letter (Fin n))) J) (globalJetOrder (Multiplicative (FullGrid (Fin n) N)) (Fintype.card (Fin 1 × Letter (Fin n))) J) (Equiv.refl (Multiplicative (FullGrid (Fin n) N)))
      (gridFourier L (fun g u => c u * realPhase (point g) u) (complexSymbol v axisFrequency))
    (∀ i j, ‖A i j‖ ≤ ((2 * (m:ℝ)^2 + 1)^(Fintype.card (Fin 1 × Letter (Fin n))) * 2^H) * (1 + K * L)^J) ∧
    ∃ D E : Matrix (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) J × (Multiplicative (FullGrid (Fin n) N))) (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) J × (Multiplicative (FullGrid (Fin n) N))) ℂ,
      Z.map τ = A + D + E ∧ D.rank ≤ bad.card * (jetIndices (Fintype.card (Fin 1 × Letter (Fin n))) J).card ∧
      ∀ i j, ‖E i j‖ ≤ (1 / 2 : ℝ)^bits

theorem signedFourier (τ : F →+* ℂ) (m L H bits J : ℕ) (K : ℝ)
    (p : Equiv.Perm (Fin n → ZMod N)) (bad : Finset (FullGrid (Fin n) N))
    (v : Fin (Fintype.card (Fin 1 × Letter (Fin n))) → Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℂ)
    (Z : Matrix (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) J × (Multiplicative (FullGrid (Fin n) N))) (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) J × (Multiplicative (FullGrid (Fin n) N))) F)
    {Ω : Set (Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℝ)} {η : ℝ}
    {f : (Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℂ) → ℂ} {coeff : (Multiplicative (FullGrid (Fin n) N)) → (Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℕ) → F}
    (hK : 0 ≤ K) (hv : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K) (hL : L ≤ m^2)
    (hpoint : ∀ x ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N x)) Ωᶜ)
    (hZ : Z = shiftedJet (jetIndices (Fintype.card (Fin 1 × Letter (Fin n))) J) (globalJetOrder (Multiplicative (FullGrid (Fin n) N)) (Fintype.card (Fin 1 × Letter (Fin n))) J) 1 coeff)
    (hr : retainedJets Ω η L H bits J v f)
    (hgood : ∀ g : (Multiplicative (FullGrid (Fin n) N)), nodeCenterPerm p g.toAdd ∉ bad → ∀ i : Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℕ, (∑ j, i j) ≤ J →
      τ (coeff g i) = holoMultiDeriv v i f
        (fun j => (Q484.FourierCut.gridPoint (flattenOne n N (nodeCenterPerm p g.toAdd)) j : ℂ)) /
          ∏ j, ((i j).factorial : ℂ)) :
    SignedApprox τ m L H bits J K p bad v Z := by
  subst Z
  let point := fun g : (Multiplicative (FullGrid (Fin n) N)) => Q484.FourierCut.gridPoint (flattenOne n N (nodeCenterPerm p g.toAdd))
  have hj : ∀ k ∈ jetIndices (Fintype.card (Fin 1 × Letter (Fin n))) J, (∑ i, k i) ≤ J :=
    fun k hk => ((mem_jetIndices (Fintype.card (Fin 1 × Letter (Fin n))) J k).mp hk).le
  have hb : (boxBad bad (nodeCenterPerm p)).card ≤ bad.card := by
    rw [Q484.Upper.boxBad, Finset.card_map]
  have hg : ∀ g ∉ boxBad bad (nodeCenterPerm p), nodeCenterPerm p g.toAdd ∉ bad :=
    fun g h h' => h ((boxBad_iff bad (nodeCenterPerm p) g).mpr h')
  obtain ⟨c,hc,D,E,he,hd,hε,_⟩ := fourierApprox_retained (jetIndices (Fintype.card (Fin 1 × Letter (Fin n))) J) hj
    (globalJetOrder (Multiplicative (FullGrid (Fin n) N)) (Fintype.card (Fin 1 × Letter (Fin n))) J) (Equiv.refl (Multiplicative (FullGrid (Fin n) N))) _ hb τ coeff point v f hr
    (fun g h => hpoint _ (hg g h)) (fun g h => hgood g (hg g h)) (fourierApprox_symbol hK hv)
  have hmass := retained_mass hL c hc
  refine ⟨c,hc,hmass,?_,D,E,he,hd,hε⟩
  intro i j
  exact (fourierApprox_pow_bound (L := L) _ hj (globalJetOrder (Multiplicative (FullGrid (Fin n) N)) (Fintype.card (Fin 1 × Letter (Fin n))) J)
    (Equiv.refl (Multiplicative (FullGrid (Fin n) N))) point c v hK hv i j).trans (mul_le_mul_of_nonneg_right hmass (by positivity))

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.signedFourier



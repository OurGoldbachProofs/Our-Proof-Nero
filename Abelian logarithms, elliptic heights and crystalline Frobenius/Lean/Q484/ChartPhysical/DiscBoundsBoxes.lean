import Q484.ChartPhysical.DiscBoxes
import Q484.ChartPhysical.DiscWord
import Q484.ChartPhysical.DiscRanks
open Q484.General
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
namespace Q484.ChartPhysical
open Q484.ReceivingFull
open Q484.Tensor Finset
open scoped Fin.CommRing
set_option maxRecDepth 4096
set_option pp.maxSteps 100
set_option Elab.async false
set_option synthInstance.maxHeartbeats 15000
open Q484.Criterion
open Q484.Local Q484.Smooth
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial Q484.PositiveSection

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8200
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 50000
open Q484.Scales Q484.FourierCut
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 80000

theorem discBoundsBoxes {K F Cp : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field F] [NumberField F] [Algebra K F]
    [NormedField Cp] [CharZero Cp] [Algebra K Cp]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] Cp))
    {V : AbelianVariety K} {E : VectorExtension V}
    {J : Type} [Fintype J] {n : ℕ} (m D power : ℕ) (α : ℝ) (d₀ k₀ : ℕ) (paper : Bool) [NeZero (m^power)] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base J)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (label : (Fin n → ZMod (m^power)) →+ fieldRows E.total F)
    (v : Fin n → Cp) (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod (m^power))
    {A B' : Type} {k : ℕ} (m₀ : ℕ) [DecidableEq (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) (sectionOrder paper m k₀))]
    (q : BoundedAlphabet (A × B') k m₀ → MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F)
    (cut c c₀ : ℕ) (size prec S : ℝ)
    (Z : (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B' →
      Matrix (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) (sectionOrder paper m k₀) × FullGrid (Fin n) (m^power)) (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) (sectionOrder paper m k₀) × FullGrid (Fin n) (m^power)) F)
    (U₀ : Matrix (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) (sectionOrder paper m k₀) × FullGrid (Fin n) (m^power)) (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) (sectionOrder paper m k₀) × FullGrid (Fin n) (m^power)) F) (bounds :
      JetDiscBounds p place σ C Δ (flattenShift n) label v b m₀ (sectionOrder paper m k₀) q cut ⌊(smoothR m)^31⌋₊ c c₀ size prec S (precision α m D * (smoothR m)^d₀) Z U₀) :
    let l := Fintype.card (Fin 1 × Letter (Fin n))
    let N := m^power
    let order := sectionOrder paper m k₀
    let n₀ := ⌊(smoothR m)^31⌋₊
    let budget := precision α m D * (smoothR m)^d₀
    let h := flattenShift n
    (cut:ℝ) ≤ budget ∧
    (∀ u, ((q u).totalDegree:ℝ) ≤ budget) ∧
    (∀ (ψ : F →ₐ[K] ℂ) u, simplexMass (MvPolynomial.map ψ.toRingHom (q u)) ≤ (2:ℝ)^budget) ∧
    let idx := globalJetOrder (FullGrid (Fin n) N) l order
    let i := h.symm (.inl ())
    let e := shiftBlock h
    let jet := fun u x j => zeroSpecialize (discLetter h C label i e Δ (q u) cut order x j)
    let places := primesOverFinset place (𝓞 F)
    let Ξ := (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B'
    letI : DecidableEq (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) := fun a b => instDecidableEqProd a b
    let U₁ : Matrix (JetIndex l order × Multiplicative (FullGrid (Fin n) N))
      (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) F := U₀
    let Z₁ : Ξ → Matrix (JetIndex l order × Multiplicative (FullGrid (Fin n) N))
      (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) F := Z
    let perm := discJetPerm b l order
    let raw := boundedExtension m₀ (fun _ : Unit => fun u =>
      shiftedJet (jetIndices l order) idx 1 (jet u)) ()
    ∃ x : ∀ w, Fin n → receiveField F p place w,
      (∀ w, ∃ φ : receiveField F p place w →+* Cp, Isometry φ ∧
        (∀ a, φ (algebraMap F (receiveField F p place w) a) = σ w a) ∧ φ ∘ x w = v) ∧
    ∃ corr : Matrix (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) F,
    ∃ lift : Ideal (𝓞 F) → Ξ → Matrix (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) F, ∃ bad : ℕ,
    let shift := fun v r => waveShear (perm v) (raw r) *
      (waveShear (perm v) corr).map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) +
      (lift v r).map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
    (∀ v ∈ places, ∀ j (g : Multiplicative (FullGrid (Fin n) N)), perm v (j,g) = (j,discAutomorphism b v g)) ∧
    (∀ v ∈ places, ∀ r, (lift v r).rank ≤ bad + (1-corr).rank) ∧
    (1-corr).rank * n₀ ≤ 2*c*Fintype.card (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) ∧
    bad * n₀ ≤ Fintype.card (JetIndex l order × Multiplicative (FullGrid (Fin n) N)) * (1+c₀) ∧
    (∀ v ∈ places, ∀ r i j, ((shift v r i j).totalDegree:ℝ) ≤ S) ∧
    (∀ (τ : InfinitePlace F), ∀ v ∈ places, ∀ r i j a,
      ‖τ.embedding ((shift v r i j).coeff a)‖ ≤ Real.exp S) ∧
    jointEnvelope (fun z => ∃ v : ↥places, ∃ r i j a, (shift v.val r i j).coeff a = z) S ∧
    (∀ w : ↥places, let ρ := algebraMap F (receiveField F p place w)
      ∀ t a, boundedLetter m₀ a → a.isLeft = true → ∀ r i j,
      localPair ((2:ℝ)^size) ((2:ℝ)^(-40*(2*prec))) (ρ ((Z₁ ((t,a),r) * U₁) i j))
        (MvPolynomial.eval (x w) (MvPolynomial.map ρ (shift w.val ((t,a),r) i j)))) ∧
    DiscBoxes C m D power α d₀ k₀ paper label Δ c c₀ S
      (fun w : ↥places => perm w.val) (fun w (u : BoundedAlphabet (A × B') k m₀) => shift w.val (trueIndex u)) := by
  intro l N order n₀ budget h
  obtain ⟨hcut,hq,hm,x,hx,corr,lift,bad,hπ,hl,hc,hb,hd,ha,henv,hpair⟩ :=
    JetDiscBounds.multiplicative p place σ C Δ h label v b m₀ order q cut n₀ c c₀ size prec S budget Z U₀ bounds
  refine ⟨hcut,hq,hm,x,hx,corr,lift,bad,hπ,hl,hc,hb,hd,ha,henv,hpair,?_⟩
  have hS : 0 ≤ S := by
    obtain ⟨f,a,_,ha',_,_,cost⟩ := henv
    apply le_trans _ (cost ∅)
    unfold coefficientCost
    rw [Finset.sum_empty,zero_add]
    exact Finset.sum_nonneg (fun v _ => mul_nonneg (by positivity) (ha' v))
  refine appliedDiscBoxes C m D power α d₀ k₀ paper label Δ c c₀ S _ _ q cut hS hcut hq hm
    corr (fun w u => lift w.val (trueIndex u)) bad ?_
    (fun w u => hd _ w.property (trueIndex u))
    (fun τ w u => ha τ _ w.property (trueIndex u)) ?_
  · intro w r
    exact discRanksWith (fun a b => instDecidableEqProd a b) (smoothR m)
      corr (lift w.val (trueIndex r)) (hl _ w.property (trueIndex r)) hc hb
  · intro w r
    let idx := globalJetOrder (FullGrid (Fin n) N) l order
    let jet := fun u x j => zeroSpecialize (discLetter h C label (h.symm (.inl ())) (shiftBlock h)
      Δ (q u) cut order x j)
    let raw := fun u => shiftedJet (jetIndices l order) idx 1 (jet u)
    have hh := discWordTrue m₀ raw r
    dsimp only
    rw [hh]

#print axioms discBoundsBoxes
end Q484.ChartPhysical

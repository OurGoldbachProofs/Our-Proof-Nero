import Q484.HeightFull.ChartArgument
import Q484.Main.JetDiscBounds
import Q484.HeightFull.ChartWords
import Q484.ReceivingFull.Full
import Q484.ReceivingFull.Candidate
open Q484.General
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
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


open Q484.HeightGrid Q484.Crystal
set_option maxHeartbeats 4000000
theorem chart_disc_substitution {K F Cp : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field F] [NumberField F] [Algebra K F]
    [NontriviallyNormedField Cp] [CharZero Cp] [Algebra K Cp]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] Cp] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] Cp))
    {V : AbelianVariety K} {E : VectorExtension V}
    {J : Type} [Fintype J] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base J)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (v : Fin n → Cp) (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    {A B' : Type} {k : ℕ} (m₀ order : ℕ) [DecidableEq (JetIndex l order)]
    (q : BoundedAlphabet (A × B') k m₀ → MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F)
    (cut n₀ c c₀ : ℕ) (size prec S budget : ℝ)
    (Z : (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B' →
      Matrix (JetIndex l order × FullGrid (Fin n) N) (JetIndex l order × FullGrid (Fin n) N) F)
    (U₀ : Matrix (JetIndex l order × FullGrid (Fin n) N) (JetIndex l order × FullGrid (Fin n) N) F)
    (bounds : JetDiscBounds p place σ C Δ h label v b m₀ order q cut n₀ c c₀ size prec S budget Z U₀)
    {I J₁ : Type} (x : MarkParam I J₁ → ℚ_[p]) (row col : J₁ → I)
    (scale : ℕ) (u : Fin n → Option (MarkIndex I J₁))
    (hv : v = algebraMap ℚ_[p] Cp ∘ (chartArgument row col scale x ∘ u)) :
    let idx := globalJetOrder (FullGrid (Fin n) N) l order
    let i := h.symm (.inl ())
    let e := shiftBlock h
    let jet := fun u x j => zeroSpecialize (discLetter h C label i e Δ (q u) cut order x j)
    let places := primesOverFinset place (𝓞 F)
    let Ξ := (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B'
    let perm := fun v => shiftPerm (jetIndices l order) idx (discPermutation b v)
    let raw := boundedExtension m₀ (fun _ : Unit => fun u =>
      shiftedJet (jetIndices l order) idx 1 (jet u)) ()
    ∃ corr : Matrix (JetIndex l order × FullGrid (Fin n) N) (JetIndex l order × FullGrid (Fin n) N) F,
    ∃ lift : Ideal (𝓞 F) → Ξ → Matrix (JetIndex l order × FullGrid (Fin n) N) (JetIndex l order × FullGrid (Fin n) N) F, ∃ bad : ℕ,
    let shift := fun v r => waveShear (perm v) (raw r) *
      (waveShear (perm v) corr).map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) +
      (lift v r).map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
    (∀ v ∈ places, ∀ j (g : Multiplicative (FullGrid (Fin n) N)), perm v (j,g.toAdd) = (j,(discAutomorphism b v g).toAdd)) ∧
    (∀ v ∈ places, ∀ r, (lift v r).rank ≤ bad + (1-corr).rank) ∧
    (1-corr).rank * n₀ ≤ 2*c*Fintype.card (JetIndex l order × FullGrid (Fin n) N) ∧
    bad * n₀ ≤ Fintype.card (JetIndex l order × FullGrid (Fin n) N) * (1+c₀) ∧
    (∀ v ∈ places, ∀ r i j, ((shift v r i j).totalDegree:ℝ) ≤ S) ∧
    (∀ (τ : InfinitePlace F), ∀ v ∈ places, ∀ r i j a,
      ‖τ.embedding ((shift v r i j).coeff a)‖ ≤ Real.exp S) ∧
    jointEnvelope (fun z => ∃ v : ↥places, ∃ r i j a, (shift v.val r i j).coeff a = z) S ∧
    ∀ w : ↥places, let ρ := algebraMap F (receiveField F p place w)
      ∀ t a, boundedLetter m₀ a → a.isLeft = true → ∀ r i j,
      localPair ((2:ℝ)^size) ((2:ℝ)^(-40*(2*prec))) (ρ ((Z ((t,a),r) * U₀) i j))
        (MvPolynomial.eval (algebraMap ℚ_[p] (receiveField F p place w) ∘ x)
          (MvPolynomial.map ρ (chartSubstitution row col scale u (shift w.val ((t,a),r) i j)))) := by
  intro idx i e jet places Ξ perm raw
  obtain ⟨_,_,_,z,hz,corr,lift,bad,hperm,hlift,hcorr,hbad,deg,arch,env,pair⟩ := bounds
  refine ⟨corr,lift,bad,hperm,hlift,hcorr,hbad,deg,arch,env,?_⟩
  intro w
  obtain ⟨φ,iso,_,eq⟩ := hz w
  have compat (y : ℚ_[p]) : φ (algebraMap ℚ_[p] (receiveField F p place w) y) =
      algebraMap ℚ_[p] Cp y := by
    refine DenseRange.induction_on (Padic.denseRange_ratCast p) y
      (isClosed_eq (iso.continuous.comp (continuous_algebraMap ℚ_[p] _))
        (continuous_algebraMap ℚ_[p] Cp)) ?_
    intro a
    simp
  have zeq : z w = chartArgument row col scale (algebraMap ℚ_[p] (receiveField F p place w) ∘ x) ∘ u := by
    funext i
    simp only [Function.comp_apply, ← chartArgument_map]
    apply iso.injective
    exact (congrFun (eq.trans hv) i).trans (compat (chartArgument row col scale x (u i))).symm
  have H := pair w
  rw [zeq] at H
  intro ρ t a ha hl r i j
  rw [chartSubstitution_eval]
  dsimp only at H
  exact H t a ha hl r i j

end Q484.Main





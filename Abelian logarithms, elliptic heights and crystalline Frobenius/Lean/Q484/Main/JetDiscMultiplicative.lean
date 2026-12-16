import Q484.Main.JetDiscBounds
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
set_option maxRecDepth 8200
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 50000

/-- Invariance of the receiving inequalities under a change of the
finite enumeration and equality test of the same register set. -/
private theorem changeEnumeration {X : Type} (estimate : Fintype X → DecidableEq X → Prop)
    (f₁ f₂ : Fintype X) (e₁ e₂ : DecidableEq X) (h : estimate f₁ e₁) : estimate f₂ e₂ := by
  cases Subsingleton.elim f₁ f₂
  cases Subsingleton.elim e₁ e₂
  exact h

theorem JetDiscBounds.multiplicative {K F Cp : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field F] [NumberField F] [Algebra K F]
    [NormedField Cp] [CharZero Cp] [Algebra K Cp]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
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
    (U₀ : Matrix (JetIndex l order × FullGrid (Fin n) N) (JetIndex l order × FullGrid (Fin n) N) F) (bounds :
      JetDiscBounds p place σ C Δ h label v b m₀ order q cut n₀ c c₀ size prec S budget Z U₀) :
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
    ∀ w : ↥places, let ρ := algebraMap F (receiveField F p place w)
      ∀ t a, boundedLetter m₀ a → a.isLeft = true → ∀ r i j,
      localPair ((2:ℝ)^size) ((2:ℝ)^(-40*(2*prec))) (ρ ((Z₁ ((t,a),r) * U₁) i j))
        (MvPolynomial.eval (x w) (MvPolynomial.map ρ (shift w.val ((t,a),r) i j))) := by
  obtain ⟨hc,hd,hm,x,hx,corr,lift,bad,hπ,hl,hr,hb,hd',ha,he,hlocal⟩ := bounds
  refine ⟨hc,hd,hm,x,hx,corr,lift,bad,discJetPerm_apply b l order,?_⟩
  let idx := globalJetOrder (FullGrid (Fin n) N) l order
  let i := h.symm (.inl ())
  let e := shiftBlock h
  let jet := fun u x j => zeroSpecialize (discLetter h C label i e Δ (q u) cut order x j)
  let places := primesOverFinset place (𝓞 F)
  let perm := fun w => shiftPerm (jetIndices l order) idx (discPermutation b w)
  let raw := boundedExtension m₀ (fun _ : Unit => fun u =>
    shiftedJet (jetIndices l order) idx 1 (jet u)) ()
  let X := JetIndex l order × FullGrid (Fin n) N
  let estimate := fun (ft : Fintype X) (eq : DecidableEq X) =>
    letI : Fintype (JetIndex l order × FullGrid (Fin n) N) := ft
    letI : DecidableEq (JetIndex l order × FullGrid (Fin n) N) := eq
    let shift := fun v r => waveShear (perm v) (raw r) *
      (waveShear (perm v) corr).map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) +
      (lift v r).map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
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
        (MvPolynomial.eval (x w) (MvPolynomial.map ρ (shift w.val ((t,a),r) i j)))
  have out := changeEnumeration estimate
    (inferInstance : Fintype (JetIndex l order × FullGrid (Fin n) N))
    (inferInstance : Fintype (JetIndex l order × Multiplicative (FullGrid (Fin n) N)))
    (inferInstance : DecidableEq (JetIndex l order × FullGrid (Fin n) N))
    (fun (a b : JetIndex l order × Multiplicative (FullGrid (Fin n) N)) => instDecidableEqProd a b)
    ⟨hl,hr,hb,hd',ha,he,hlocal⟩
  exact ⟨out.1,out.2.1,out.2.2.1,out.2.2.2.1,out.2.2.2.2.1,out.2.2.2.2.2.1,out.2.2.2.2.2.2⟩

end Q484.Main
#print axioms Q484.Main.JetDiscBounds.multiplicative

import Q484.ReceivingFull.Node

namespace Q484.ReceivingFull
open Q484.Criterion Q484.Smooth Q484.General Q484.Local Q484.Tensor Q484.Division
open NumberField IsDedekindDomain MvPolynomial
open scoped Classical
set_option maxHeartbeats 1000000

theorem assemble {K F T J V D G B : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Fintype D] [DecidableEq D] [AddGroup G] [Fintype G] [DecidableEq G]
    [Fintype B] [Nonempty B] (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {k : ℕ} (m : ℕ)
    (raw : BoundedAlphabet (T × J) k m → Matrix (D × G) (D × G) (MvPolynomial V F))
    (π : Ideal (𝓞 F) → Equiv.Perm (D × G))
    (U₀ corr : Matrix (D × G) (D × G) F)
    (x : ∀ w, V → receiveField F p place w)
    (q n c degree : ℕ) (A H budget size prec : ℝ)
    (hdeg : (degree:ℝ) ≤ budget) (ha : A ≤ Real.exp budget) (hh : H ≤ budget)
    (embed : B → G) (accept : ↥(primesOverFinset place (𝓞 F)) → G → Prop)
    (Φ : Ideal (𝓞 F) → Equiv.Perm G)
    (hq : 0 < q) (hn : n ≤ q)
    (hgood : ∀ w y, (Finset.univ.filter fun t => ¬ accept w (y + embed t)).card * q ≤ Fintype.card B)
    (hr : (1-U₀).rank * n ≤ Fintype.card (D × G) * c) :
    let W := primesOverFinset place (𝓞 F)
    let Ξ := (T × ((Fin k → ℤ) ⊕ Finset (Fin k))) × J
    ∀ (Z : Ξ → Matrix (D × G) (D × G) F) (lift : Ideal (𝓞 F) → Ξ → Matrix (D × G) (D × G) F),
    let out := fun v r => waveShear (π v) (raw (boundedPick m r)) *
      (waveShear (π v) corr).map (C : F →+* MvPolynomial V F) +
      (lift v r).map (C : F →+* MvPolynomial V F)
    (∀ v, ∀ hv : v ∈ W, ∀ r, (lift v r).rank ≤
      (Finset.univ.filter (fun y => ¬ accept ⟨v,hv⟩ (Φ v y))).card * Fintype.card D +
        (1 - U₀).rank + (1 - corr).rank) →
    jointEnvelope (fun z => ∃ v : ↥W, ∃ r i j e, (out v.val r i j).coeff e = z) H →
    (∀ v ∈ W, ∀ r i j, (out v r i j).totalDegree ≤ degree) →
    (∀ (τ : InfinitePlace F), ∀ v ∈ W, ∀ r i j e, ‖τ.embedding ((out v r i j).coeff e)‖ ≤ A) →
    (∀ w : ↥W, let ρ := algebraMap F (receiveField F p place w)
      ∀ t a, boundedLetter m a → a.isLeft = true → ∀ r i j,
      localPair ((2:ℝ)^size) ((2:ℝ)^(-40*(2*prec))) (ρ ((Z ((t,a),r) * U₀) i j))
        (eval (x w) (MvPolynomial.map ρ (out w.val ((t,a),r) i j)))) →
    ∃ L : Ideal (𝓞 F) → Ξ → Matrix (D × G) (D × G) F, ∃ bad : ℕ,
    let shift := fun v r => waveShear (π v) (boundedExtension m (fun _ : Unit => raw) () r) *
      (waveShear (π v) corr).map (C : F →+* MvPolynomial V F) +
      (L v r).map (C : F →+* MvPolynomial V F)
    (∀ v ∈ W, ∀ r, (L v r).rank ≤ bad + (1-corr).rank) ∧
    bad * n ≤ Fintype.card (D × G) * (1+c) ∧
    (∀ v ∈ W, ∀ r i j, ((shift v r i j).totalDegree:ℝ) ≤ budget) ∧
    (∀ (τ : InfinitePlace F), ∀ v ∈ W, ∀ r i j e, ‖τ.embedding ((shift v r i j).coeff e)‖ ≤ Real.exp budget) ∧
    jointEnvelope (fun z => ∃ v : ↥W, ∃ r i j e, (shift v.val r i j).coeff e = z) budget ∧
    ∀ w : ↥W, let ρ := algebraMap F (receiveField F p place w)
      ∀ t a, boundedLetter m a → a.isLeft = true → ∀ r i j,
      localPair ((2:ℝ)^size) ((2:ℝ)^(-40*(2*prec))) (ρ ((Z ((t,a),r) * U₀) i j))
        (eval (x w) (MvPolynomial.map ρ (shift w.val ((t,a),r) i j))) := by
  intro W Ξ Z lift out hl he hd hi hp
  obtain ⟨bad,hlift,hbad⟩ := bad_lift_budget embed accept (fun w => Φ w.val)
    U₀ corr (fun w : ↥W => lift w.val) hq hn hgood hr (le_refl (1+c)) (fun w => hl w.val w.property)
  obtain ⟨hl',hd',ha',he',hp'⟩ := node_bounds p place m raw π corr x bad degree A H budget size prec
    hdeg ha hh (fun r => Z r * U₀) lift (fun v hv => hlift ⟨v,hv⟩) he hd hi hp
  exact ⟨boundedLift m (fun v u => lift v ((u.1.1,u.2.val),u.1.2)),bad,hl',hbad,hd',ha',he',hp'⟩

#print axioms assemble
end Q484.ReceivingFull

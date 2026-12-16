import Q484.ReceivingFull.Assemble
import Q484.ReceivingFull.TrueBlock
import Q484.ReceivingFull.Node
import Q484.ReceivingFull.CoeffBudget
import Q484.ReceivingFull.DiscBudget
open Q484.General
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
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

theorem fullReceiving {K F Cp : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field F] [NumberField F] [Algebra K F]
    [NontriviallyNormedField Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [CharZero Cp] [Algebra K Cp]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] [NormedAlgebra ℚ_[p] Cp]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] Cp))
    (hσ : ∀ w a, ‖σ w a‖ = ‖algebraMap F (receiveField F p place w) a‖)
    {V : AbelianVariety K} {E : VectorExtension V}
    {J : Type} [Fintype J] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → Cp) → E.ambientPoints Cp}
    {C : RegularChart E.total base J} {radius δ : ℝ}
    {Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C radius δ)
    (hD : SectionDirectionsL (E := E) C params good Δ)
    (τ : F →ₐ[K] ℂ)
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (log : E.points →+ (Fin n → Cp)) (hlog : E.normalizedLog p params log) (R : E.points)
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    (accept : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop)
    (zero : ep 0 = 0)
    (hmarked : ∀ w x, receivingPoints E (σ w) (gridBlock Q label x none) =
      receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) x) none) +
        ep (((x.1.val : Cp)/N) • log R))
    (add : ∀ a b : Fin n → Cp, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ep (a+b) = ep a + ep b)
    (ultra : ∀ a b : Cp, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hδ : 0 < δ) (hd1 : δ ≤ 1) (hprime : ¬p ∣ N) (hv : ‖log R‖ < δ/2)
    (ry : ∀ w y, accept w y → ∀ j, rowBound E C.U C.coord radius
      (receivingPoints E (σ w) (gridBlock 0 label y j)))
    (hrad : 0 < radius)
    (rx : ∀ w x, accept w (discShear (b w) x) → ∀ j, rowBound E C.U C.coord radius
      (receivingPoints E (σ w) (gridBlock Q label x j)))
    {g s c e₀ height Cinc : ℕ} {H₀ G : ℝ}
    (sel : gridSelection (E := E) C Q label place p g s c e₀ height Cinc H₀ G)
    {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    (hsize : Fintype.card T = s) (hg : 0 < g)
    (hTor : Fintype.card (Fin n → ZMod N) = N^(2*g))
    (hcg : Fintype.card (Option (Fin n)) * g ≤ c) (B : ℝ)
    (budget : H₀ * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
      ((Fintype.card T).choose (g+1) : ℝ) * G ≤ B - Real.log N)
    {A B' : Type} {k : ℕ} (m₀ order : ℕ)
    [Nonempty (JetIndex l order)] [DecidableEq (JetIndex l order)]
    (q : BoundedAlphabet (A × B') k m₀ → MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F)
    (W : Fin l → (Unit ⊕ (Option (Fin n) × J)) →
      MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F)
    (d₀ b₀ : ℕ) (Hq Hw : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d₀)
    (he : ∀ t j, (W t j).totalDegree ≤ b₀)
    (hc : jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) Hq)
    (hw : jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) Hw)
    (hpA : ∀ (ψ : F →+* ℂ) u m, ‖ψ ((q u).coeff m)‖ ≤ Real.exp Hq)
    (hwA : ∀ (ψ : F →+* ℂ) t j m, ‖ψ ((W t j).coeff m)‖ ≤ Real.exp Hw)
    (hG : 0 ≤ Hw)
    (hjet : ∀ x, chartKeep C 0 label x → ∀ j,
      algebraicJet (fun t => zeroWordD W t) (MvPolynomial.aeval (zeroTupleCoord C label x)) (MvPolynomial.X j) =
        letterCoordinates C 0 label (h.symm (.inl ())) (shiftBlock h) Δ x j)
    [Fintype (BoundedAlphabet (A × B') k m₀)]
    (Hpoint : ℝ) (hH : 0 ≤ Hpoint)
    (hpoint : ∀ x (hx : chartKeep C 0 label x), jointEnvelope (K := F)
      (fun z => ∃ j u, sectionValue C.U (C.coord u)
        (gridBlock 0 label x j).toMul.left (hx j) = z) Hpoint)
    (q₁ : ℕ)
    (hq₁ : 0 < q₁)
    (ht₁ : 3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
      Fintype.card (FullGrid (Fin n) N)) * s.choose c) < q₁^c)
    (ha₁ : ∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ accept w (x + gridTorsionEmbed (Fin n) N a)).card * q₁ ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N))
    (fw : fullBallApproximation F)
    (n₀ : ℕ) (hn : n₀^2 ≤ Fintype.card T)
    (cost : ℝ) (hcost : 0 ≤ cost)
    (hcst : 1 + c * (((Fintype.card T:ℝ)+1)^c * (((Fintype.card T:ℝ)+1)^c + 1)) ≤ (2:ℝ)^cost)
    (U₀ : Matrix (JetIndex l order × FullGrid (Fin n) N) (JetIndex l order × FullGrid (Fin n) N) F)
    (qbits : BoundedAlphabet (A × B') k m₀ → ℕ) (bitsMax : ℕ) (root : F) (hr : root ^ 2 = -1)
    (hbits : ∀ u, qbits u ≤ bitsMax)
    (hden : ∀ u m, ∃ a c : ℤ, (2:F)^(qbits u) * (q u).coeff m = (a:F) + (c:F) * root)
    (size prec S : ℝ) (hp : 0 ≤ prec) (hs : 0 ≤ size)
    (c₀ : ℕ) (hnq : n₀ ≤ q₁)
    (hu : (1-U₀).rank * n₀ ≤ Fintype.card (JetIndex l order × FullGrid (Fin n) N) * c₀) :
    let idx := globalJetOrder (FullGrid (Fin n) N) l order
    let cut := discCutoff bitsMax d₀ order radius δ (2*prec)
    let Hrecv := (bitsMax:ℝ)*Real.log 2 + (d₀:ℝ)*Real.log (max 1 radius) + ((cut+order:ℕ):ℝ)*Real.log (1/δ)
    let i := h.symm (.inl ())
    let e := shiftBlock h
    let d := cut + order + (d₀ + (cut + order)*b₀)
    let H₁ := zeroDiscHeight J n l cut order
      (zeroWordHeight (Unit ⊕ (Option (Fin n) × J)) l (cut+order) d₀ b₀ Hq Hw)
    let degree := 2*(cut+order)+cut
    let H := H₁ + Real.log (((degree+1)^Fintype.card (Fin n ⊕ (Fin n × Fin n)) : ℕ) : ℝ)
    let jet := fun u x j => zeroSpecialize (discLetter h C label i e Δ (q u) cut order x j)
    let marked := fun u => letterCoeff (q u) ∘ letterCoordinates C Q label i e Δ
    let Z₀ := fun u => shiftedJet (jetIndices l order) idx 1 (marked u)
    let logSize := Real.log (((d:ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin n) × J)))
    let aMax := (H + height*Real.log N*d + logSize) / Real.log 2
    let hTotal := (H + (B + height*Real.log N)*d + logSize + Hrecv) / Real.log 2
    let t := Fintype.card T
    let M := S/1000
    ∀ (Z : (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B' → Matrix (JetIndex l order × FullGrid (Fin n) N) (JetIndex l order × FullGrid (Fin n) N) F)
    (hZ : ∀ u, Z (trueIndex u) = Z₀ u)
    (rate : ℝ) (rates : letterRates p place rate (fun u => Option.elim u 1 Z * U₀))
    (hrate : rate ≤ size)
    (hS : 1000 ≤ S)
    (hbits' : max 0 (ballThreshold F + (t:ℝ) * (H + (Hpoint + Real.log N)*d + logSize)) +
      Real.log 2 ≤ M * Real.log 2)
    (htotal : hTotal ≤ M)
    (hfac : (c:ℝ) * Real.log (t.factorial:ℝ) ≤ M)
    (hcost' : cost ≤ M) (ha : aMax ≤ M)
    (hc' : Real.log ((c:ℝ)+1) ≤ M) (hy : Real.log (((t:ℝ)+1)^c) ≤ M)
    (hcard : Real.log (Fintype.card (JetIndex l order × FullGrid (Fin n) N):ℝ) ≤ M)
    (hsize' : size ≤ M)
    (hrecv : Hrecv + (c:ℝ) * Real.log (t.factorial:ℝ) ≤ M * Real.log 2)
    (hp' : prec ≤ M) (hprime' : Real.log (p:ℝ) ≤ M) (hball : ballThreshold F ≤ M)
    (hdeg : discCutoffCost radius δ * ((bitsMax:ℝ)+d₀+order+2*prec+1) ≤ S),
    let places := primesOverFinset place (𝓞 F)
    let Ξ := (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B'
    let perm := fun v => shiftPerm (jetIndices l order) idx (discPermutation b v)
    let raw := boundedExtension m₀ (fun _ : Unit => fun u =>
      shiftedJet (jetIndices l order) idx 1 (jet u)) ()
    ∃ x : ∀ w, Fin n → receiveField F p place w,
      (∀ w, ∃ φ : receiveField F p place w →+* Cp, Isometry φ ∧
        (∀ a, φ (algebraMap F (receiveField F p place w) a) = σ w a) ∧ φ ∘ x w = log R) ∧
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
        (MvPolynomial.eval (x w) (MvPolynomial.map ρ (shift w.val ((t,a),r) i j))) := by
  intro idx cut Hrecv i e d H₁ degree H jet marked Z₀ logSize aMax hTotal t M
  intro Z hZ rate rates hrate hS hbits' htotal hfac hcost' ha hc' hy hcard hsize' hrecv hp' hprime' hball hdeg
  intro places Ξ perm raw
  let bits := discBits (ballThreshold F) t d (Fintype.card (Unit ⊕ (Option (Fin n) × J))) N H Hpoint
  let L := discScale bits t c Hrecv size
  have hb := discBits_spec (ballThreshold F) t d (Fintype.card (Unit ⊕ (Option (Fin n) × J))) N H Hpoint
  have hb' : (bits:ℝ) ≤ M := discBits_le (vars := Fintype.card (Unit ⊕ (Option (Fin n) × J)))
    (H := H) (Hpoint := Hpoint) (d := d) (N := N) (t := t) (threshold := ballThreshold F) hbits'
  have hL' : L ≤ M := discScale_le hsize' hb' hrecv
  obtain ⟨hL,hm,hbound⟩ := discScale_spec bits t c degree Hrecv size hd1
  have hs' : (2:ℝ)^(-40*(2*prec)) ≤ (2:ℝ)^size :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hp, hs])
  obtain ⟨x,hφ,corr,lift,hrank,henv,hdegree,harch,hl,hpair⟩ :=
    receivingShift (T := T) (D := JetIndex l order) (U := BoundedAlphabet (A × B') k m₀)
      (A := A) (B' := B') (k := k) p place σ hσ ctrl hD τ h Q label log hlog R b accept zero hmarked add ultra
      hδ hd1 hprime hv ry hrad rx sel hsize hg hTor hcg B budget order q W d₀ b₀ Hq Hw hd he hc hw
      hpA hwA hG hjet idx (fun _ _ => rfl) Hpoint hH hpoint q₁ hq₁ ht₁ ha₁ fw n₀ bits hn
      cost hcost hcst U₀ qbits bitsMax root hr hbits hden m₀ (boundedPick m₀) Z size prec L hp hs'
      hL hm hb (trueBlock_receive p place Z Z₀ U₀ rates hrate hZ)
      (trueBlock_match Z Z₀ U₀ hZ) hbound
  obtain ⟨hh,hA⟩ := coeff_budget p bits t c (Fintype.card (JetIndex l order × FullGrid (Fin n) N)) hTotal cost aMax L prec
    (ballThreshold F) S hL hp hS hb' htotal hfac hcost' ha hc' hy hcard hL' hp' hprime' hball
  have hd' : (degree:ℝ) ≤ S :=
    (discCutDegreeBudget bitsMax d₀ order radius δ prec hδ hd1 hp).2.1.trans hdeg
  have stage₁ := assemble (K := K) (F := F) (V := Fin n)
    (B := Option (Fin n) → Fin n → ZMod N)
    (D := JetIndex l order) (G := FullGrid (Fin n) N) (T := A) (J := B') (k := k)
    p place m₀ (fun u => shiftedJet (jetIndices l order) idx 1 (jet u)) perm U₀ corr x
    q₁ n₀ c₀ degree _ _ S size prec hd' hA hh
  have stage₂ := stage₁ (gridTorsionEmbed (Fin n) N) accept
    (discPermutation b) hq₁ hnq ha₁ hu
  have stage₃ := stage₂ Z lift
  have stage₄ := stage₃ hl
  have stage₅ := stage₄ henv
  have stage₆ := stage₅ hdegree
  have stage₇ := stage₆ harch
  obtain ⟨L',bad,hl',hbad,hd'',ha',he',hp''⟩ := stage₇ hpair
  exact ⟨x,hφ,corr,L',bad,discJetPerm_apply b l order,hl',hrank,hbad,hd'',ha',he',hp''⟩

#print axioms fullReceiving
end Q484.ReceivingFull

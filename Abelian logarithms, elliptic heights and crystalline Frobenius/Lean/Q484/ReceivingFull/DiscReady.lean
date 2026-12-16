import Q484.ReceivingFull.Ready
import Q484.Main.JetDiscBounds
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

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem jet_disc_ready {K F Cp : Type} [Field K] [NumberField K] [Algebra K ℂ]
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
    (hcg : Fintype.card (Option (Fin n)) * g ≤ c)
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
    (n₀ : ℕ)
    (U₀ : Matrix (JetIndex l order × FullGrid (Fin n) N) (JetIndex l order × FullGrid (Fin n) N) F)
    (qbits : BoundedAlphabet (A × B') k m₀ → ℕ) (bitsMax : ℕ) (root : F) (hr : root ^ 2 = -1)
    (hbits : ∀ u, qbits u ≤ bitsMax)
    (hden : ∀ u m, ∃ a c : ℤ, (2:F)^(qbits u) * (q u).coeff m = (a:F) + (c:F) * root)
    (size prec S : ℝ)
    (c₀ : ℕ) (hnq : n₀ ≤ q₁)
    (hu : (1-U₀).rank * n₀ ≤ Fintype.card (JetIndex l order × FullGrid (Fin n) N) * c₀)
    (hReady : Ready F J n N l p g s height c m₀ order d₀ b₀ n₀ bitsMax H₀ G radius δ Hq Hw Hpoint size prec S)
    (budget : ℝ) :
    let idx := globalJetOrder (FullGrid (Fin n) N) l order
    let cut := discCutoff bitsMax d₀ order radius δ (2*prec)
    let i := h.symm (.inl ())
    let e := shiftBlock h
    let marked := fun u => letterCoeff (q u) ∘ letterCoordinates C Q label i e Δ
    let Z₀ := fun u => shiftedJet (jetIndices l order) idx 1 (marked u)
    ∀ (Z : (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B' → Matrix (JetIndex l order × FullGrid (Fin n) N) (JetIndex l order × FullGrid (Fin n) N) F)
    (hZ : ∀ u, Z (trueIndex u) = Z₀ u)
    (rate : ℝ) (rates : letterRates p place rate (fun u => Option.elim u 1 Z * U₀))
    (hrate : rate ≤ size)
    (hcut : (cut:ℝ) ≤ budget)
    (hdegree : ∀ u, ((q u).totalDegree:ℝ) ≤ budget)
    (hmass : ∀ (ψ : F →ₐ[K] ℂ) u, simplexMass (MvPolynomial.map ψ.toRingHom (q u)) ≤ (2:ℝ)^budget),
    JetDiscBounds p place σ C Δ h label (log R) b m₀ order q cut n₀ c c₀ size prec S budget Z U₀ := by
  intro idx cut i e marked Z₀ Z hZ rate rates hrate hcut hdegree hmass
  rw [← hsize] at hReady
  unfold Ready at hReady
  obtain ⟨hp, hs, hn, hcst, hS, hbits', htotal, hfac, hcost', ha, hc', hy, hcard, hsize', hrecv, hp', hprime', hball, hdeg⟩ := hReady
  let B := H₀ * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
      ((Fintype.card T).choose (g+1) : ℝ) * G + Real.log N
  have hB : H₀ * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
      ((Fintype.card T).choose (g+1) : ℝ) * G ≤ B - Real.log N := by
    unfold B
    rw [add_sub_cancel_right]
  refine ⟨hcut, hdegree, hmass, ?_⟩
  exact fullReceiving (T := T) (A := A) (B' := B') (k := k)
    p place σ hσ ctrl hD τ h Q label log hlog R b accept zero hmarked add ultra
    hδ hd1 hprime hv ry hrad rx sel hsize hg hTor hcg B hB m₀ order q W d₀ b₀ Hq Hw hd he hc hw
    hpA hwA hG hjet Hpoint hH hpoint q₁ hq₁ ht₁ ha₁ fw n₀ hn
    (m₀ : ℝ) (Nat.cast_nonneg _) hcst U₀ qbits bitsMax root hr hbits hden size prec S hp hs c₀ hnq hu
    Z hZ rate rates hrate hS hbits' htotal hfac hcost' ha hc' hy hcard hsize' hrecv hp' hprime' hball hdeg

#print axioms jet_disc_ready
end Q484.ReceivingFull

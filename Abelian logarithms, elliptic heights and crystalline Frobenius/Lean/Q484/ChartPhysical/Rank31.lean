import Q484.ReceivingFull.DiscReady
import Q484.ReceivingFull.ReceivingScales
import Q484.ReceivingFull.Extract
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

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open Q484.Scales Filter
set_option linter.unusedVariables false
private theorem marked_rank31 {I F : Type} [Field F] [Fintype I] [DecidableEq I]
    (U : Matrix I I F) (R : ℝ) (cc : ℕ) (hR : 1 ≤ R)
    (h : ((1-U).rank : ℝ) * R^31 ≤ (Fintype.card I : ℝ) * (2 * (cc:ℝ))) :
    (1-U).rank * ⌊R^31⌋₊ ≤ Fintype.card I * (2*cc) := by
  have h₁ : (⌊R^31⌋₊:ℝ) ≤ R^31 :=
    (Nat.floor_le (by positivity : 0 ≤ R^31))
  exact_mod_cast (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (1-U).rank)).trans h


theorem installed_receiving31 {m D : ℕ → ℕ} (scale : PaperScale m D)
    {α z expo : ℝ} (hα : 0 < α) (hz : 64 ≤ z) (J : Type) [Fintype J]
    (k n l p g height c b₀ e₁ : ℕ) (hb : 3*(((g:ℝ)+5)*z)+1 ≤ expo)
    (B H₀ G radius δ Hw : ℝ) (hδ : 0 < δ) (hd1 : δ ≤ 1)
    (d₀ D₀ d' w₀ : ℕ) (hd₀ : k+75 ≤ d₀) (Q₀ : ℝ) (hQ₀ : 1 ≤ Q₀)
    (a : ℕ) (ha : d₀+2+(62*(g+1)+4) ≤ a) :
    ∀ᶠ r in atTop,
    let m₀ := m r
    let X := smoothR m₀
    let N := m₀^k
    let order := m₀ * ⌈X⌉₊^(k+65)
    let prec := precision α m₀ (D r)
    let s := ⌈X^31⌉₊^2
    let n₀ := ⌊X^31⌋₊
    let M := ⌈precision 0 m₀ (D r) * X^((d₀+1:ℕ):ℝ)⌉₊
    let deg := ((n+1)*(D₀+d'+2)+2)*(M+1)
    let bitsMax := deg*(Fintype.card (Unit ⊕ (Option (Fin n) × J)) + w₀*⌈Real.logb 2 X⌉₊)+1+M/2+1
    let Hq := (bitsMax:ℝ)*Real.log 2 + Real.log (max 1
      (Real.exp (((↑(n+1:ℕ):ℝ)*(3+Real.log Q₀)+2)*M)*Real.exp ((m₀:ℝ)*X)+2))
    let size := (m₀:ℝ)*X^((a+135:ℕ):ℝ)
    let cut := discCutoff bitsMax deg order radius δ (2*prec)
    ∀ {K F Cp : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field F] [NumberField F] [Algebra K F]
    [NontriviallyNormedField Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [CharZero Cp] [Algebra K Cp]
    [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] [NormedAlgebra ℚ_[p] Cp]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] Cp))
    (hσ : ∀ w a, ‖σ w a‖ = ‖algebraMap F (receiveField F p place w) a‖)
    {V : AbelianVariety K} {E : VectorExtension V}
    [NeZero N] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → Cp) → E.ambientPoints Cp}
    {C : RegularChart E.total base J}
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
    (hprime : ¬p ∣ N) (hv : ‖log R‖ < δ/2)
    (ry : ∀ w y, accept w y → ∀ j, rowBound E C.U C.coord radius
      (receivingPoints E (σ w) (gridBlock 0 label y j)))
    (hrad : 0 < radius)
    (rx : ∀ w x, accept w (discShear (b w) x) → ∀ j, rowBound E C.U C.coord radius
      (receivingPoints E (σ w) (gridBlock Q label x j)))
    {e₀ Cinc : ℕ}
    (sel : gridSelection (E := E) C Q label place p g s c e₀ height Cinc H₀ G)
    (hg : 0 < g)
    (hTor : Fintype.card (Fin n → ZMod N) = N^(2*g))
    (hcg : Fintype.card (Option (Fin n)) * g ≤ c)
    (hfield : (Module.finrank ℚ F:ℝ)+Q484.Division.rootDiscr F ≤ B*(m₀:ℝ)^e₁)
    (W : Fin l → (Unit ⊕ (Option (Fin n) × J)) →
      MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F)
    (he : ∀ t j, (W t j).totalDegree ≤ b₀)
    (hw : jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) Hw)
    (hwA : ∀ (ψ : F →+* ℂ) t j m, ‖ψ ((W t j).coeff m)‖ ≤ Real.exp Hw)
    (hG : 0 ≤ Hw)
    (hjet : ∀ x, chartKeep C 0 label x → ∀ j,
      algebraicJet (fun t => zeroWordD W t) (MvPolynomial.aeval (zeroTupleCoord C label x)) (MvPolynomial.X j) =
        letterCoordinates C 0 label (h.symm (.inl ())) (shiftBlock h) Δ x j)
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
    (hnq : n₀ ≤ q₁) (hP : Hpoint ≤ X^z)
    {A B' : Type}
    [Nonempty (JetIndex l order)] [DecidableEq (JetIndex l order)]
    [Fintype (BoundedAlphabet (A × B') k m₀)]
    (im : K) (him : im^2 = -1)
    (Z : (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B' → Matrix (JetIndex l order × FullGrid (Fin n) N) (JetIndex l order × FullGrid (Fin n) N) F)
    (q : BoundedAlphabet (A × B') k m₀ → MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F)
    (qbits : BoundedAlphabet (A × B') k m₀ → ℕ)
    (hZ : ∀ u, Z (trueIndex u) = shiftedJet (jetIndices l order)
      (globalJetOrder (FullGrid (Fin n) N) l order) 1
      (letterCoeff (q u) ∘ letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) Δ))
    (hd : ∀ u, (q u).totalDegree ≤ deg)
    (hc : jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) Hq)
    (hpA : ∀ (ψ : F →+* ℂ) u m, ‖ψ ((q u).coeff m)‖ ≤ Real.exp Hq)
    (hbits : ∀ u, qbits u ≤ bitsMax)
    (hden : ∀ u m, ∃ a c : ℤ, (2:F)^(qbits u) * (q u).coeff m = (a:F) + (c:F) * algebraMap K F im)
    (cc : ℕ)
    (U₀ : Matrix (JetIndex l order × FullGrid (Fin n) N) (JetIndex l order × FullGrid (Fin n) N) F)
    (hu : ((1-U₀).rank:ℝ)*X^31 ≤ Fintype.card (JetIndex l order × FullGrid (Fin n) N)*(2*(cc:ℝ)))
    (rates : letterRates p place ((m₀:ℝ)*X^((d₀+2+(62*(g+1)+4)+130:ℕ):ℝ))
      (fun u => Option.elim u 1 Z * U₀)),
    JetDiscBounds p place σ C Δ h label (log R) b m₀ order q cut n₀ c (2*cc)
      size prec (prec*X^expo) (prec*X^d₀) Z U₀ := by
  have hA : 0 ≤ ((↑(n+1:ℕ):ℝ)*(3+Real.log Q₀)+2) := by
    have hq := Real.log_nonneg hQ₀
    positivity
  filter_upwards [receiving_scales scale hα hz J k n l p g height c b₀ e₁ hb
    B H₀ G radius δ Hw ((a+135:ℕ):ℝ) hδ hd1 d₀ ((n+1)*(D₀+d'+2)+2) w₀ 1 hd₀ _ hA,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with r horizon hX
  intro m₀ X N order prec s n₀ M deg bitsMax Hq size cut
  intro K F Cp _ _ _ _ _ _ _ _ _ _ _ _ place _ _ _ σ hσ V E inst base params good ep C Δ
  intro ctrl hD τ h Q label log hlog R b accept zero hmarked add ultra hprime hv ry hrad rx
  intro e₀ Cinc sel hg hTor hcg hfield W he hw hwA hG hjet Hpoint hH hpoint q₁ hq₁ ht₁ ha₁ fw hnq hP
  intro A B' _ _ _ im him Z q qbits hZ hd hc hpA hbits hden cc U₀ hu rates
  have hx : 1 ≤ X := hX
  have ht : 0 < s := pow_pos (Nat.ceil_pos.mpr (pow_pos (zero_lt_one.trans_le hx) _)) _
  let _ : NeZero s := ⟨ht.ne'⟩
  have hr : (algebraMap K F im)^2 = -1 := by rw [← map_pow,him,map_neg,map_one]
  have hrate : (m₀:ℝ)*X^((d₀+2+(62*(g+1)+4)+130:ℕ):ℝ) ≤ size := by
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
      (by exact_mod_cast (show d₀+2+(62*(g+1)+4)+130 ≤ a+135 by omega))) (Nat.cast_nonneg _)
  obtain ⟨ready,hall⟩ := horizon F hfield ((m₀:ℝ)*X) Hpoint (by rw [pow_one]) hP
  obtain ⟨hcut,hdegree,hmass⟩ := hall (K := K) q hd hpA
  have hsquare : n₀^2 ≤ s := by
    have hle : n₀ ≤ ⌈X^31⌉₊ := by
      exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ X^31)).trans (Nat.le_ceil (X^31))
    exact Nat.pow_le_pow_left hle 2
  exact jet_disc_ready (T := Fin s) (A := A) (B' := B') (k := k)
    p place σ hσ ctrl hD τ h Q label log hlog R b accept zero hmarked add ultra
    hδ hd1 hprime hv ry hrad rx sel (Fintype.card_fin s) hg hTor hcg m₀ order q W deg b₀ Hq Hw
    hd he hc hw hpA hwA hG hjet Hpoint hH hpoint q₁ hq₁ ht₁ ha₁ fw n₀ U₀ qbits bitsMax
    (algebraMap K F im) hr hbits hden size prec (prec*X^expo) (2*cc) hnq
    (marked_rank31 U₀ X cc hx hu) ⟨ready.1, ready.2.1, hsquare, ready.2.2.2⟩ (prec*X^d₀) Z hZ _ rates hrate hcut hdegree hmass

#print axioms installed_receiving31
end Q484.ChartPhysical


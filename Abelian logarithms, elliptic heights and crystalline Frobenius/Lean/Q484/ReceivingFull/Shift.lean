import Q484.Criterion.DiscCorrection
import Q484.Criterion.BoundedAlphabet
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Tensor Finset
open scoped Fin.CommRing
set_option maxRecDepth 4096
open Q484.Criterion
open Q484.Local Q484.Smooth
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial Q484.PositiveSection

set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem receivingShift {K F Cp : Type} [Field K] [NumberField K] [Algebra K ℂ]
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
    {D U : Type} (order : ℕ)
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F)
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
    [Fintype D] [Nonempty D] [DecidableEq D] [Fintype U]
    (idx : D × FullGrid (Fin n) N ≃ FullGrid (Fin n) N × ↥(jetIndices l order))
    (hidx : ∀ k i, (idx (k,i)).1 = i)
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
    (n₀ bits : ℕ) (hn : n₀^2 ≤ Fintype.card T)
    (cost : ℝ) (hcost : 0 ≤ cost)
    (hcst : 1 + c * (((Fintype.card T:ℝ)+1)^c * (((Fintype.card T:ℝ)+1)^c + 1)) ≤ (2:ℝ)^cost)
    (U₀ : Matrix (D × FullGrid (Fin n) N) (D × FullGrid (Fin n) N) F)
    (qbits : U → ℕ) (bitsMax : ℕ) (root : F) (hr : root ^ 2 = -1)
    (hbits : ∀ u, qbits u ≤ bitsMax)
    (hden : ∀ u m, ∃ a c : ℤ, (2:F)^(qbits u) * (q u).coeff m = (a:F) + (c:F) * root)
    {A B' : Type} {k : ℕ} (m₀ : ℕ)
    (pick : (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B' → U)
    (trueBlock : (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B' →
      Matrix (D × FullGrid (Fin n) N) (D × FullGrid (Fin n) N) F)
    (size prec L : ℝ) (hp : 0 ≤ prec) (hs : (2:ℝ)^(-40*(2*prec)) ≤ (2:ℝ)^size)
    (hL : 0 ≤ L) (hm : (2:ℝ)^size ≤ (2:ℝ)^L) :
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
    let Z := fun u => shiftedJet (jetIndices l order) idx 1 (marked u) * U₀
    ∀ (hb : ballThreshold F + Fintype.card T *
      (H + (Hpoint + Real.log N)*d + Real.log (((d:ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin n) × J)))) ≤ bits * Real.log 2)
    (hz : ∀ w u i j, ‖algebraMap F (receiveField F p place w) (Z u i j)‖ ≤ (2:ℝ)^size)
    (hmatch : ∀ t a, boundedLetter m₀ a → a.isLeft = true → ∀ r,
      trueBlock ((t,a),r) * U₀ = Z (pick ((t,a),r)))
    (hbound : max 1 (max ((2:ℝ)^bits)
      ((2:ℝ)^(Hrecv / Real.log 2) * ((Fintype.card T).factorial:ℝ)^c)) *
      (max 1 (δ/2))^degree ≤ (2:ℝ)^L)
    , ∃ x : ∀ w, Fin n → receiveField F p place w,
      (∀ w, ∃ φ : receiveField F p place w →+* Cp, Isometry φ ∧
        (∀ a, φ (algebraMap F (receiveField F p place w) a) = σ w a) ∧ φ ∘ x w = log R) ∧
    let Φ := discPermutation b
    let G := FullGrid (Fin n) N
    let W := primesOverFinset place (𝓞 F)
    let raw := fun u => shiftedJet (jetIndices l order) idx 1 (jet u)
    let π := fun v => shiftPerm (jetIndices l order) idx (Φ v)
    let σ := fun w => algebraMap F (receiveField F p place w)
    let logSize := Real.log (((d:ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin n) × J)))
    let aMax := (H + height*Real.log N*d + logSize) / Real.log 2
    let hTotal := (H + (B + height*Real.log N)*d + logSize + Hrecv) / Real.log 2
    let e := ⌈L / (Real.log p / Real.log 2)⌉₊
    let m := 2*e + ⌈40*(2*prec) / (Real.log p / Real.log 2)⌉₊ + 1
    let C₀ := (Real.exp (ballThreshold F) * (p : ℝ) ^ m / (p : ℝ) ^ e)^2
    let heightBound := ((bits + hTotal + Real.log (((Fintype.card T).factorial : ℝ)^c) / Real.log 2 + cost) * Real.log 2 +
        (2*(e:ℝ)*Real.log p + Real.log (max 1 ((Fintype.card (D × G):ℝ)*C₀))) + Real.log 2)
    let Y := ((Fintype.card T:ℝ)+1)^c
    let maxCoeff := ((2:ℝ)^aMax + c * (Y * ((2:ℝ)^aMax * Y + 1))) + Fintype.card (D × G) * C₀
    let I := (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B'
    ∃ corr : Matrix (D × G) (D × G) F, ∃ lift : Ideal (𝓞 F) → I → Matrix (D × G) (D × G) F,
    let shift := fun v r => waveShear (π v) (raw (pick r)) *
      (waveShear (π v) corr).map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) +
      (lift v r).map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
    (1 - corr).rank * n₀ ≤ 2 * c * Fintype.card (D × G) ∧
    jointEnvelope (K := F) (fun z => ∃ v : ↥W, ∃ r i j a, (shift v.val r i j).coeff a = z) heightBound ∧
    (∀ v ∈ W, ∀ r i j, (shift v r i j).totalDegree ≤ degree) ∧
    (∀ (τ : InfinitePlace F), ∀ v ∈ W, ∀ r i j a, ‖τ.embedding ((shift v r i j).coeff a)‖ ≤ maxCoeff) ∧
    (∀ v, ∀ hv : v ∈ W, ∀ r, (lift v r).rank ≤
      (Finset.univ.filter (fun y => ¬ accept ⟨v,hv⟩ (Φ v y))).card * Fintype.card D +
        (1 - U₀).rank + (1 - corr).rank) ∧
    ∀ w : ↥W, ∀ t a, boundedLetter m₀ a → a.isLeft = true → ∀ r i j,
      localPair ((2:ℝ)^size) ((2:ℝ)^(-40*(2*prec))) (σ w ((trueBlock ((t,a),r) * U₀) i j))
        (MvPolynomial.eval (x w) (MvPolynomial.map (σ w) (shift w.val ((t,a),r) i j))) := by
  intro cut Hrecv i e d H₁ degree H jet marked Z hb hz hmatch hbound
  obtain ⟨x,hφ,hx,hfamily⟩ := discCutoffFamily p place σ hσ ctrl hD τ h Q label log hlog R b
    accept zero hmarked add ultra hδ hd1 hprime hv ry hrad rx
  obtain ⟨_,hrecv,_,_,hcoeff,hclose⟩ := hfamily U q qbits bitsMax d₀ order (2*prec) root
    (mul_nonneg (by norm_num) hp) hr hbits hden hd
  refine ⟨x,hφ,?_⟩
  obtain ⟨corr,lift,hrank,henv,hdeg,harch,_,hpair⟩ :=
    markedDiscFactors C Q label place p sel hsize hg hTor hcg B budget order h cut i e Δ
      q W d₀ b₀ Hq Hw hd he hc hw hpA hwA hG hjet idx hidx Hpoint Hrecv hH hpoint hrecv
      q₁ (fun v => accept ((receivingIndex F place).symm v)) hq₁ ht₁
      (fun v => ha₁ ((receivingIndex F place).symm v)) hcoeff fw n₀ bits hn cost hcost hcst
      (discPermutation b) x U₀ accept ((2:ℝ)^size) (2*prec) L (δ/2) hs hL hm hx hb hz hbound hclose
  refine ⟨corr, fun v r => lift v (pick r), hrank, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨f,g,hf,hg,hfin,hinf,hcost'⟩ := henv
    refine ⟨f,g,hf,hg,?_,?_,hcost'⟩
    · rintro v z ⟨w,r,j,k,a,ha⟩
      exact hfin v z ⟨w,pick r,j,k,a,ha⟩
    · rintro v z ⟨w,r,j,k,a,ha⟩
      exact hinf v z ⟨w,pick r,j,k,a,ha⟩
  · intro v hv r j k
    exact hdeg ⟨v,hv⟩ (pick r) j k
  · intro τ v hv r j k a
    exact harch τ ⟨v,hv⟩ (pick r) j k a
  · intro v hv r
    exact (hpair ⟨v,hv⟩ (pick r)).1
  · intro w t a ha hleft r j k
    rw [hmatch t a ha hleft r]
    exact (hpair w (pick ((t,a),r))).2 j k

#print axioms receivingShift
end Q484.ReceivingFull

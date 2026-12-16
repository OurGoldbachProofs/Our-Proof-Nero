import Q484.Main.JetWordExclusion
import Q484.PositiveSection.MovingPaperWord
import Q484.Main.JetSpectralPlane

namespace Q484.Main
open Q484.Division Q484.Upper Q484.General Q484.Quant Q484.Scales Filter
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping
open scoped Classical NumberField
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxRecDepth 12000
set_option Elab.async false
set_option exponentiation.threshold 1100
set_option linter.unusedVariables false

open Q484.PositiveSection

open Q484.FourierCut Q484.Corners Q484.Arch Q484.MovingCompare
open scoped Fin.CommRing
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 50000
set_option pp.maxSteps 200

private theorem word_decider {K X Ξ V : Type} [Field K] [NumberField K] [Fintype X]
    (places : Finset (Ideal (𝓞 K))) (terms : Ideal (𝓞 K) → Ξ → Matrix X X (MvPolynomial V K))
    (len : ℕ) (height : ℝ) {d₁ : DecidableEq X}
    (h : letI : DecidableEq X := d₁
         jointEnvelope (fun z => ∃ v : ↥places, ∃ L : List Ξ, L.length ≤ len ∧
           ∃ i j e, ((L.map (terms v.val)).prod i j).coeff e = z) height ∧
         ∀ v ∈ places, ∀ L : List Ξ, L.length ≤ len → ∀ i j,
           let q := (L.map (terms v)).prod i j
           q.totalDegree ≤ ⌊height⌋₊ ∧ ∀ τ : K →ₐ[ℚ] ℂ, ∑ e ∈ q.support, ‖τ (q.coeff e)‖ ≤
             (2:ℝ) ^ height) :
    letI : DecidableEq X := Classical.typeDecidableEq X
    jointEnvelope (fun z => ∃ v : ↥places, ∃ L : List Ξ, L.length ≤ len ∧
      ∃ i j e, ((L.map (terms v.val)).prod i j).coeff e = z) height ∧
    ∀ v ∈ places, ∀ L : List Ξ, L.length ≤ len → ∀ i j,
      let q := (L.map (terms v)).prod i j
      q.totalDegree ≤ ⌊height⌋₊ ∧ ∀ τ : K →ₐ[ℚ] ℂ, ∑ e ∈ q.support, ‖τ (q.coeff e)‖ ≤
        (2:ℝ) ^ height := by
  rw [Subsingleton.elim d₁ (Classical.typeDecidableEq X)] at h
  exact h

theorem jet_moving_exclusion {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) (n d₀ cc : ℕ) (hd₀ : 2 ≤ d₀)
    {a α E b f j z₀ : ℝ} (ha : 0 < a) (hα : 0 < α) (hlt : α < 2*a)
    (hE : (d₀:ℝ)-1 ≤ E) (hf₀ : E+2 ≤ f) (hb : 50 ≤ b) (huf : 18*b+1 ≤ f) (hj : f+1 ≤ j)
    (hz : max (3*(10*z₀)+1) (2*(10*z₀+1)+1)+1 ≤ j)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base ℂ]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (e₁ : ℕ) (B : ℝ) (dirs : Finset (Fin n → ℤ)) (poly : MvPolynomial (Fin n) ℚ)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (T : ImageTarget) (hT : T.ordinary) (embedding : ℝ × ℝ → T.Y)
    (iso : ∀ x y, T.dist (embedding x) (embedding y) = cartesianLength x y) :
    ∀ᶠ i in atTop,
    let m₀ := seq i
    let β := Fin ⌈Q484.Scales.X m₀^3⌉₊
    let R := smoothR m₀
    let J := m₀ * ⌈R⌉₊^(k+65)
    let N := m₀^k
    let L := jetOrder m₀
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    let G := Multiplicative (FullGrid (Fin n) N)
    let e := targetWord k (flattenShift n)
    let P₂ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₂ (Fin k → β)
    let s := gridS k m₀
    let B₀ := ⌈Q484.Scales.X m₀^3⌉₊
    let r := k*(B₀*d)
    let m := d^k*B₀^k
    let W₀ := Fin k × β → JetIndex d J
    let Y := JetIndex (fullᶜ).card L × (((P₂ → ZMod N) × W₀) × (Fin r → Fin N))
    ∀ [NeZero N],
    let H := Fintype.card Y
    let U := auxU k m₀
    let y := gridY m₀
    let D := Fintype.card (sliceData H m N s)
    let width := ⌈Real.exp (Real.log D + Real.log H + 1 + 7*Real.log 2 + 600*Real.log U)⌉₊
    let copies := uniformActive (N^m) width (U*((waveIndices y).card+1))
    let prec := precision a m₀ (deg i)
    let height := prec*R^(18*b)
    let coeffMass := (2:ℝ)^height
    let tol := (2:ℝ)^(-3*prec*R^((j+8)+1))
    let δ := (1/2:ℝ)^(⌈precision 0 m₀ (deg i) * R^((d₀+1:ℕ):ℝ)⌉₊ / 8)
    ∀ {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module ℂ V]
    [Algebra Base K] [FiniteDimensional Base K]
    [Nonempty ↥(primesOverFinset place (𝓞 K))] [Nonempty (K →ₐ[Base] ℂ)]
      (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
      (D₁ : Matrix (Fin d) (Fin d) ℂ) (hDM : D₁ * shiftBasisMatrix (flattenShift n) period t mark = 1)
      (idx : Fin r ≃ Fin k × β × Fin d)
      (coord : Fin m ≃ ↥full × (Fin k → Letter (Fin n)))
      (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N))
      (σ₀ : K →ₐ[ℚ] ℂ) (imag : Base) (himag : imag ^ 2 = -1) (χ₀ : G → G →* Kˣ) (hχ : Function.Injective χ₀),
    let τ := σ₀.toRingHom
    let I := Fin (m*s) × Bool
    let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let M := fun _ : Fin k => shiftBasisMatrix (flattenShift n) period t mark
    let h := pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n))
    let P₀ := allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))
    let X := Subtype P₀ × ((RetainedBox full m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))
    letI : DecidableEq X := Classical.typeDecidableEq X
    let values := sample k (2*Real.pi*Complex.I) (scaledPeriod period t (2*Real.pi*Complex.I)) (t mark)
    let encode := fun a : I => fun l : ((Fin k → ℤ) ⊕ Finset (Fin k)) => (a,l)
    ∀ (A : Ξ → Matrix X X K) (hi : S.index = m₀) (hs : sampledBounds values m₀ k N S)
    (corr : Matrix X X K)
    (hcorr : ((1-corr).rank:ℝ)*R^29 ≤ Fintype.card X * (8*(cc:ℝ)))
    (rates : letterRates p place ((m₀:ℝ)*R^E) (fun i => A i * corr))
    (fw : complexBallApproximation K)
    (direction : Fin n → ℤ) (hdir : direction ∈ dirs)
    (sign : Ξ → ℤ) (hsign : ∀ r, sign r = 1 ∨ sign r = -1)
    (ζ : K) (hζ : ζ^N = 1)
    (Q : Fin k × β → G → Fin d → ZMod N)
    (shift : Ideal (𝓞 K) → Ξ × (Fin k × β) →
      Matrix (JetIndex d J × G) (JetIndex d J × G) (MvPolynomial (Fin n) K))
    (mass : InfinitePlace K → ℝ)
    (hd : ∀ v ∈ primesOverFinset place (𝓞 K), ∀ r i j, ((shift v r i j).totalDegree:ℝ) ≤ prec*R^b)
    (hA : ∀ τ : InfinitePlace K, ∀ v ∈ primesOverFinset place (𝓞 K), ∀ r i j e,
      ‖τ.embedding ((shift v r i j).coeff e)‖ ≤ mass τ)
    (hmax : ∀ τ, mass τ ≤ Real.exp (prec*R^b))
    (henv : jointEnvelope (fun z => ∃ v : ↥(primesOverFinset place (𝓞 K)),
      ∃ r i j e, (shift v.val r i j).coeff e = z) (prec*R^b))
    (den : Ideal (𝓞 K)) (hden : den ≠ ⊥) (he : normalizedLogNorm den ≤ prec*R^b)
    (hclear : ∀ i j, IdealClears den (corr i j))
    (hbound : ∀ (τ : K →+* ℂ) i j, ‖τ (corr i j)‖ ≤ Real.exp (prec*R^b)),
    let w := movingDirection β (jetCoefficients K k direction poly ∘ e)
    let letters := fun v => movingMaskPolynomial P₀ full m₀ L J (fun l : Ξ => l.2)
      (movingBlocks P₀ full m₀ L J sign w (fun _ => χ₀) ζ Q) corr (shift v)
    ∀ (x : ∀ v, Fin n → receiveField K p place v)
    (hlocal : ∀ v t l, boundedLetter m₀ l → ∀ i j,
      ‖algebraMap K (receiveField K p place v) ((A (encode t l) * corr) i j) -
        eval (x v) (MvPolynomial.map (algebraMap K (receiveField K p place v))
          (letters v.val (encode t l) i j))‖ ≤ (2 : ℝ)^(-50*prec))
    (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ B*(m₀:ℝ)^e₁)
    (fiber : ∀ v ∈ primesOverFinset place (𝓞 K),
      ∀ (node : Fin n → Fin (U^100*((0+1)*((m*s+2)*⌊height⌋₊))+1)) (φ : K →ₐ[Base] ℂ),
      OrbitFiber (m₂ := m₀) (fun l => (letters v l).map (eval (fun j => ((node j).val : K))))
        φ.toRingHom encode Y (Fin copies) (Fin width) U (Fintype.card X / (8*U^500)) y
        ((2:ℝ)^((m₀:ℝ)^(10:ℝ))) ((2:ℝ)^(prec*R^(3*(10*z₀)+1)))
        ((2:ℝ)^(prec*R^(2*(10*z₀+1)+1))) (tol+tol)),
    (0 < Fintype.card X → ∀ {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁),
    let χ := fun _ : Fin k × β => χ₀
    let W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)
    let q := fun _ : Fin k × β => fun y : G => (shiftQ (flattenShift n) N y).toAdd
    let hq : ∀ a, Function.Bijective (q a) := fun _ => (shiftQ (flattenShift n) N).bijective
    let fr := fun p => globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)) col
    let U := jointMatrix (fun a => simplexSampleU τ (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD τ (χ a) J (D₁) (q a))
    let u := fun p => coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p)
    let ideal : I → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ := fun t l => passiveTransport E₀ E₁ (globalPassiveCore (fr (gridActive t)) row col U) *
      selectionAlphabet N Finset.univ (u (gridActive t)) (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)
        (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) l *
      passiveTransport E₁ E₀ (globalPassiveCore (fr (gridActive t)) row col V.transpose).transpose

    physicalOutput X I k K m₀ d₀ R δ τ (fun a l => A (a,l)) ideal) →
    False := by
  let plan := jet_spectral_plane targets ord ext flux T hT embedding iso
  refine (((jet_word_exclusion scale hk n d₀ cc hd₀ ha hα hlt hE hf₀ huf hj hz
      p place e₁ B (Fin n) plan).and
    (movingPaperWord scale k dirs poly (flattenShift n) a b ha.le hb)).and
    ((jet_dimensions scale hk n).and (scale.m_top.eventually (eventually_ge_atTop 2)))).mono ?_
  intro i both
  intro m₀ β R J N L d G e P₂ full s B₀ r m W₀ Y nz H U y D width copies prec height coeffMass tol δ
  intro K V _ _ _ _ _ _ _ _ period t mark D₁ hDM idx coord S σ₀ imag himag χ hχ
  intro τ I Ξ M h P₀ X values encode A hi hs corr hcorr rates fw
  intro direction hdir sign hsign ζ hζ Q shift mass hd hA hmax henv den hden he hclear hbound
  intro w letters x hlocal hfield fiber split
  have hp : 0 < Q484.Scales.X m₀ := by
    have hm' : 1 < m₀ := both.2.2
    exact div_pos (Real.log_pos (by exact_mod_cast hm')) (Real.log_pos (by norm_num))
  letI : Nonempty β := ⟨⟨0, Nat.ceil_pos.mpr (pow_pos hp 3)⟩⟩
  letI : Nonempty (Fin k) := ⟨⟨0,lt_of_lt_of_le (by decide : 0 < 2) hk⟩⟩
  refine (both.2.1 idx S hi).elim fun _ rest => rest.elim fun _ dims => ?_
  have hx := dims.2.2.2.2.2.2.1
  have hx₀ := dims.2.2.2.2.2.2.2.1
  have word := both.1.2 (K := K) (G := G) (Ξ := Ξ) (l := k) P₀ hx hx₀ direction hdir
    (primesOverFinset place (𝓞 K)) (fun l => l.2) sign (fun _ => χ) ζ Q shift mass hd hA hmax
    henv hsign (fun _ => hχ) hζ corr den hden he hclear hbound
  have estimates := word_decider (primesOverFinset place (𝓞 K)) letters (k*(3*2^k)) height word
  have exclude := both.1.1 (K := K) (V := V) period t mark D₁ hDM idx coord S σ₀ imag himag χ hχ
    A hi hs corr hcorr rates fw letters x
  have localStep := exclude estimates.1 estimates.2
  exact localStep hlocal hfield fiber split

end Q484.Main
#print axioms Q484.Main.jet_moving_exclusion

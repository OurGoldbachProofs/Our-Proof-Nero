import Q484.Main.CorrectedWordExclusion
import Q484.MovingCompare.JetAlignedDimensions
import Q484.Main.JetLocalProduct
import Q484.Main.JetLocalScale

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
set_option maxHeartbeats 690000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 50000
set_option pp.maxSteps 200

theorem jet_word_exclusion {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) (n d₀ cc : ℕ) (hd₀ : 2 ≤ d₀)
    {a α E u f j z₀ : ℝ} (ha : 0 < a) (hα : 0 < α) (hlt : α < 2*a)
    (hE : (d₀:ℝ)-1 ≤ E) (hf₀ : E+2 ≤ f) (huf : u+1 ≤ f) (hj : f+1 ≤ j)
    (hz : max (3*(10*z₀)+1) (2*(10*z₀+1)+1)+1 ≤ j)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base ℂ]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (e₁ : ℕ) (B : ℝ) (Vars : Type) [Fintype Vars] [DecidableEq Vars]
    {Γ : Type} (plan : PlanarInput Γ) :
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
    let height := prec*R^u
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
    (letters : Ideal (𝓞 K) → Ξ → Matrix X X (MvPolynomial Vars K))
    (x : ∀ v, Vars → receiveField K p place v)
    (henv : jointEnvelope (K := K) (fun z => ∃ v : ↥(primesOverFinset place (𝓞 K)), ∃ L : List Ξ,
      L.length ≤ k * (3 * 2^k) ∧
      ∃ i j b, ((L.map (letters v.val)).prod i j).coeff b = z) height)
    (hfamily : ∀ v ∈ primesOverFinset place (𝓞 K), ∀ L : List Ξ, L.length ≤ k * (3 * 2^k) → ∀ i j,
      let f := (L.map (letters v)).prod i j
      f.totalDegree ≤ ⌊height⌋₊ ∧ ∀ τ : K →ₐ[ℚ] ℂ, ∑ b ∈ f.support, ‖τ (f.coeff b)‖ ≤ coeffMass)
    (hlocal : ∀ v t l, boundedLetter m₀ l → ∀ i j,
      ‖algebraMap K (receiveField K p place v) ((A (encode t l) * corr) i j) -
        eval (x v) (MvPolynomial.map (algebraMap K (receiveField K p place v))
          (letters v.val (encode t l) i j))‖ ≤ (2 : ℝ)^(-50*prec))
    (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ B*(m₀:ℝ)^e₁)
    (fiber : ∀ v ∈ primesOverFinset place (𝓞 K),
      ∀ (node : Vars → Fin (U^100*((0+1)*((m*s+2)*⌊height⌋₊))+1)) (φ : K →ₐ[Base] ℂ),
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
  let dim := Fintype.card (Fin 1 × Letter (Fin n))
  have hd : 0 < dim := Fintype.card_pos
  refine (((jet_aligned_dimensions scale hk n).and
    (corrected_word_exclusion scale hk (pow_pos hd k) (jetConstant k dim) d₀ cc hd₀ ha hα hlt
      hE hf₀ huf hj hz p place e₁ B Vars plan)).and
      (jet_local_scale scale (k * (3 * 2^k)) ha hf₀)).mono ?_
  intro i combined
  have both := combined.1
  intro m₀ β R J N L d G e P₂ full s B₀ r m W₀ Y nz H U y D width copies prec height coeffMass tol δ
  intro K V _ _ _ _ _ _ _ _ period t mark D₁ hDM idx coord S σ₀ imag himag χ hχ
  intro τ I Ξ M h P₀ X values encode A hi hs corr hcorr rates fw letters x henv hfamily hlocal hfield fiber split
  let W := (P₂ → ZMod N) × ((Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N))
  have aligned := both.1 (K := K) (V := V) (d₀ := d₀) period t mark D₁ hDM idx coord S τ χ hχ δ A hi split
  refine aligned.elim fun row rest₁ => rest₁.elim fun col rest₂ =>
    rest₂.elim fun E₀ rest₃ => rest₃.elim fun Uf rest₄ => rest₄.elim fun Vf bounds => ?_
  have box := bounds.2.2.2.2
  have phys := box.2.2.2.2.2.2
  have sizes : PhysicalWordSizes width X Y m N s U y := phys.1
  letI : DecidableEq X := Classical.typeDecidableEq X
  have excludeSizes := both.2 (F := K) (I := X) (Core := Y) width sizes
    (σ := P₂ ⊕ (Fin k → β)) (η := Fin k → Letter (Fin n))
    (κ := Option (β × Fin d)) W
  have excludeGrid := excludeSizes σ₀ imag himag S values hs full col E₀
    (targetGridEmbedding e coord) coord.toEmbedding hi bounds.1 bounds.2.1 bounds.2.2.1
    bounds.2.2.2.1 box.1 box.2.1
    (globalBothRest (W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)) M h S)
    (fun p => uniformGridOffset (N := N) e coord idx p J) Uf Vf phys.2.1 phys.2.2.1 (Ξ := Ξ)
  have liftRank {Y : Type} [Fintype Y] (T : Matrix Y Y K) (x y : ℝ)
      {d₁ d₂ : DecidableEq Y}
      (h : letI : DecidableEq Y := d₁; ((1-T).rank : ℝ)*x ≤ y) :
      letI : DecidableEq Y := d₂
      ((1-T).rank : ℝ)*x ≤ y := by
    obtain rfl := Subsingleton.elim d₁ d₂
    exact h
  have rankBound := excludeGrid A corr encode
    (liftRank corr (R^29) (Fintype.card X * (8*(cc:ℝ))) hcorr)
  have atLetters := rankBound rates fw letters x
  have atHeight := atLetters henv hfamily
  have bound := combined.2
  have atLocal := atHeight (fun v t w hw mem =>
    jet_local_budget (algebraMap K (receiveField K p place v)) (x v)
      (receive_ultra K p place v) (fun a => A a * corr) (letters v.val)
      bound.1 bound.2.1 bound.2.2.1 bound.2.2.2 w hw (by
        intro a ha r s
        obtain ⟨l, hl, rfl⟩ := mem a ha
        exact ⟨rates.1 v (encode t l) r s, hlocal v t l hl r s⟩)) hfield
  have prohibit := atLocal fiber
  exact prohibit phys.2.2.2

end Q484.Main
#print axioms Q484.Main.jet_word_exclusion

import Q484.Main.JetReceivingExclusion
import Q484.Main.JetWaveBudget
import Q484.NodeVary.BoxOnlyFiber
import Q484.Main.JetSlotCost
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
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 50000
set_option pp.maxSteps 200

theorem jet_node_exclusion {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) (n d₀ cc : ℕ) (hd₀ : 2 ≤ d₀)
    {a α E b f j z₀ : ℝ} (ha : 0 < a) (hα : 0 < α) (hlt : α < 2*a)
    (hE : (d₀:ℝ)-1 ≤ E) (hf₀ : E+2 ≤ f) (hb : 50 ≤ b) (huf : 18*b+1 ≤ f) (hj : f+1 ≤ j)
    (hz : max (3*(10*z₀)+1) (2*(10*z₀+1)+1)+1 ≤ j)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base ℂ]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (e₂ b₀ c : ℕ) (C₁ : ℝ) (hz₀ : 2*((k:ℝ)+65) ≤ z₀)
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
    ∀ (hi : S.index = m₀) (hs : sampledBounds values m₀ k N S)
    (direction : Fin n → ℤ) (hdir : direction ∈ dirs)
    (sign : Ξ → ℤ) (hsign : ∀ r, sign r = 1 ∨ sign r = -1)
    (ζ : K) (hζ : ζ^N = 1)
    (Q : Fin k × β → G → Fin d → ZMod N)
    (Z : Ξ × (Fin k × β) → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (coeff : ↥(allSelections (Fin k) (β × Fin d)) → (P₂ ⊕ (Fin k → β)) → K)
    (hw : ∀ i j, τ (coeff i j) = expandMatrix (fullSelectionIndices (Fin k) (β × Fin d))
      (fullDirectionMatrix β h) i j)
    (C₀ : Matrix (JetIndex d J × G) (JetIndex d J × G) K),
    let A := letterBlocks P₀ full m₀ L J (fun l : Ξ => l.2) sign Z coeff (fun _ => χ₀) ζ Q
    let corr := globalBlocks (fun _ : Subtype P₀ =>
      globalShiftJointField (RetainedBox full m₀ L) (fun _ : Fin k × β => C₀))
    ∀ (hcorr : ((1-corr).rank:ℝ)*R^29 ≤ Fintype.card X * (8*(cc:ℝ)))
    (rates : letterRates p place ((m₀:ℝ)*R^E) (fun i => A i * corr))
    (fw : complexBallApproximation K)
    (π : Ideal (𝓞 K) → G ≃* G)
    (perm : Ideal (𝓞 K) → Equiv.Perm (JetIndex d J × G))
    (raw : Ξ × (Fin k × β) → Matrix (JetIndex d J × G) (JetIndex d J × G) (MvPolynomial (Fin n) K))
    (unmarked : Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (lift : Ideal (𝓞 K) → Ξ × (Fin k × β) → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (hπ : ∀ v ∈ primesOverFinset place (𝓞 K), ∀ j g, perm v (j,g) = (j,π v g))
    (bad : ℕ)
    (hl : ∀ v ∈ primesOverFinset place (𝓞 K), ∀ i, (lift v i).rank ≤ bad + (1 - unmarked).rank)
    (hc : (1 - unmarked).rank * ⌊R^20⌋₊ ≤ 2 * c * Fintype.card (JetIndex d J × G))
    (hbad : bad * ⌊R^20⌋₊ ≤ Fintype.card (JetIndex d J × G) * b₀),
    let shift := fun v i => waveShear (perm v) (raw i) * (waveShear (perm v) unmarked).map (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) + (lift v i).map (MvPolynomial.C : K →+* MvPolynomial (Fin n) K)
    ∀ (mass : InfinitePlace K → ℝ)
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
    ∀ {Ω : Type} [NormedField Ω] [Algebra Base Ω] [CharZero Ω]
    (σ : ↥(primesOverFinset place (𝓞 K)) → (K →ₐ[Base] Ω))
    (x : ∀ v, Fin n → receiveField K p place v) (v : Fin n → Ω)
    (hx : ∀ u, ∃ φ : receiveField K p place u →+* Ω, Isometry φ ∧
      (∀ c, φ (algebraMap K (receiveField K p place u) c) = σ u c) ∧ φ ∘ x u = v)
    (hf : aeval v poly = 0)
    (hshift : ∀ u, let ρ := algebraMap K (receiveField K p place u)
      ∀ t l, boundedLetter m₀ l → l.isLeft = true → ∀ r i j,
      localPair ((2:ℝ)^((m₀:ℝ)*R^E)) ((2:ℝ)^(-40*(2*prec))) (ρ ((Z (encode t l,r) * C₀) i j))
        (eval (x u) (MvPolynomial.map ρ (shift u.val (encode t l,r) i j))))
    (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ B*(m₀:ℝ)^e₁),
    let size := U^100*((0+1)*((m*s+2)*⌊height⌋₊))+1
    let side := ⌊(m₀:ℝ)*(deg i:ℝ)^(2*a)*R^C₁⌋₊
    let rawLetters := fun (v₀ : Ideal (𝓞 K)) (node : Fin n → Fin size) =>
      letterBlocks P₀ full m₀ L J (fun l : Ξ => l.2) sign
        (fun i => (raw i).map (eval (fun i => ((node i).val : K))))
        (fun a b => eval (fun i => ((node i).val : K)) (w a b))
        (fun _ i => (χ₀ i).comp (π v₀).symm.toMonoidHom) ζ Q
    ∀ (models : ∀ v₀ ∈ primesOverFinset place (𝓞 K), ∀ (node : Fin n → Fin size) (φ : K →ₐ[Base] ℂ),
      ∃ (ι : Type) (inst : Fintype ι),
      letI := inst
      ∃ (n₀ : ℕ) (A' : Matrix ι (Fin n₀) ℤ) (enum : Fin (d^k) ≃ ι)
        (B' : Matrix (Fin n₀) ι ℤ) (r₀ : (Fin k → Fin d) ≃ ι)
        (Sg : AddSubgroup (ι → ZMod N)) (B L : Fin k → Matrix (Fin d) (Fin d) ℂ)
        (direction : (Fin k → Fin d) → ℂ) (u : Fin n₀ → ℂ) (Wmax : ℝ),
      let v := fun t y => A' (enum y) t
      0 < n₀ ∧ n₀ ≤ d^k ∧ B' * A' = 1 ∧
      (∀ g, ‖direction g‖ ≤ (m₀:ℝ)^e₂) ∧
      (∀ t, L t * B t = 1) ∧ (∀ t i j, ‖B t i j‖ ≤ (m₀:ℝ)^e₂) ∧
      (∀ t i j, ‖L t i j‖ ≤ (m₀:ℝ)^e₂) ∧ (∀ t, ‖u t‖ ≤ (2:ℝ)^(m₀^2)) ∧
      (∀ g, ‖globalFullTransform B direction g - ∑ t, (A' (r₀ g) t : ℂ)*u t‖ ≤ ((2:ℝ)^(m₀^4))⁻¹) ∧
      Wmax ≤ 2^(prec*R^(10*z₀)) ∧
      BoxSharpStageInput (sharpδ := (2:ℝ)^(-4*prec*R^((j+8)+1)))
        (Pwide := prec) (k := r) (m := m₀) (J := jetOrder m₀) (J₀ := J) (G := G)
        r₀ Sg P₀ φ.toRingHom B direction side ⌈R⌉₊ tol (rawLetters v₀ node) Wmax ∧
      Sg.index = m₀ ∧
      (deg i : ℝ)^((1/2:ℝ) + 2*a*k*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤
        ((Sg ⊔ (ColumnMap N A').range).index : ℝ)),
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
  have hk' : 0 < k := by omega
  have hd : 0 < Fintype.card (Fin 1 × Letter (Fin n)) := Fintype.card_pos
  have hp : 0 ≤ (j+8)+1 := by linarith only [hb,huf,hj]
  refine (((jet_receiving_exclusion scale hk n d₀ cc hd₀ ha hα hlt hE hf₀ hb huf hj hz
      p place e₁ B dirs poly targets ord ext flux T hT embedding iso).and
    (Q484.NodeVary.boxOnlyFiber scale k _ hk C₁ z₀ a hz₀ ha hd e₂ _ hp)).and
    (((jet_dimensions scale hk n).and (boxPhysicalCosts scale hk hd (flattenShift n))).and
    (((jet_mask_budget scale hk cc).and (jet_wave_budget scale hk b₀ c)).and
    ((scale.coordinate_grid hk' (pow_pos hd k)).and
    ((scale.m_top.eventually (eventually_ge_atTop 2)).and
    ((smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1))))))).mono ?_
  intro i both
  intro m₀ β R J N L d G e P₂ full s B₀ r m W₀ Y nz H U y D width copies prec height coeffMass tol δ
  intro K V _ _ _ _ _ _ _ _ period t mark D₁ hDM idx coord S σ₀ imag himag χ hχ
  intro τ I Ξ M h P₀ X values encode hi hs direction hdir sign hsign ζ hζ Q Z coeff hw C₀
  intro A corr hcorr rates fw π perm raw unmarked lift hπ bad hl hc hbad
  intro shift mass hd₁ hA hmax henv den hden he hclear hbound
  intro w letters Ω _ _ _ σ x v hx hf hshift hfield size side rawLetters models split
  have exclude := both.1.1 (K := K) (V := V) period t mark D₁ hDM idx coord S σ₀ imag himag χ hχ
    hi hs direction hdir sign hsign ζ hζ Q Z coeff hw C₀ hcorr rates fw shift mass hd₁ hA hmax henv
    den hden he hclear hbound σ x v hx hf hshift hfield

  have hp₀ : 0 < Q484.Scales.X m₀ := by
    have hm' : 1 < m₀ := both.2.2.2.2.1
    exact div_pos (Real.log_pos (by exact_mod_cast hm')) (Real.log_pos (by norm_num))
  letI : Nonempty β := ⟨⟨0, Nat.ceil_pos.mpr (pow_pos hp₀ 3)⟩⟩
  letI : Nonempty (Fin k) := ⟨⟨0,hk'⟩⟩
  refine (both.2.1.1 idx S hi).elim fun _ rest => rest.elim fun _ dims => ?_
  have hx₁ := dims.2.2.2.2.2.2.1
  have hx₂ := dims.2.2.2.2.2.2.2.1
  have hsel : m = d^k*full.card := congrArg (d^k * ·) dims.2.2.1.symm
  have pack := both.2.1.2 S hi idx hx₁ hx₂
  have grid := both.2.2.2.1
  have hr : 1 ≤ R := both.2.2.2.2.2
  have hpos : 0 < ⌊R^20⌋₊ := Nat.le_floor (by simpa using (one_le_pow₀ hr : 1 ≤ R^20))
  have hstage : 1 ≤ U := le_trans (by decide : 1 ≤ 1024) grid.1
  let t₀ : I := (⟨0,grid.2.2.2.2.2.2.1⟩,false)
  let T' := Real.log D + Real.log H + 1 + 7*Real.log 2 + 600*Real.log U
  have cost := jet_slot_cost (H := H) (N := N) (s := s) (U := U) (k := k)
    (F := full.card) (dim := Fintype.card X) (D := deg i) y R hsel pack
  have wave := both.2.2.1.2
  have charge := both.2.2.1.1 _ _ hcorr
  have applyField := both.1.2 (K := K) (G := G) P₀ (s := m*s) (k' := k)
    (L₀ := Base) (V := Fin n) (size := size)
    (primesOverFinset place (𝓞 K)) (fun l : Ξ => l.2) sign raw w (fun _ => χ) ζ Q π t₀ (total := m) (r := width)
  have applyCost := applyField T' cost.1 hsel cost.2.1 cost.2.2.1
    cost.2.2.2.1 hx₁ hx₂
  have applyModels := applyCost cost.2.2.2.2.1 cost.2.2.2.2.2.1 cost.2.2.2.2.2.2.1 wave.1 models
  have applyRank := applyModels perm unmarked corr lift hπ (bad := bad) (b₀ := b₀) (c := c)
    (r₁ := Fintype.card X / (8*U^500)) hpos hl hc hbad hstage
  have applyWave := applyRank charge
  have run := applyWave wave.2
  refine exclude ?_ split
  intro v₀ hv₀ node φ
  exact run v₀ hv₀ node φ

end Q484.Main
#print axioms Q484.Main.jet_node_exclusion

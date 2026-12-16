import Q484.CompareFull.ConditionedGrid
import Q484.CompareFull.InstallBudget
import Q484.CompareFull.InstallDimension
import Q484.CompareFull.PrincipalInstall
import Q484.CompareFull.PrincipalNorm
import Q484.CompareFull.PrincipalRow
import Q484.CompareFull.AlphabetLocalized
namespace Q484.CompareFull
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
def RawGrid (L : Type) [Field L] [NumberField L] (imag : L)
    (M : ℕ → ℕ) (D : ℕ → ℝ) (k d p e₁ power : ℕ) (E₀ z K₀ C₀ ηWeight accuracy : ℝ)
    (vcount : ℕ) (b₀ cGrid : ℝ) (a : ℕ) (u T A C : ℝ) (i₀ : ℕ)
    (test : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀ ^ k)) → ((Fin k → Fin d) → ℂ) → Prop) : Prop :=
    let m := M i₀
    let N := m ^ k
    let s := gridS k m
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let slots := k*(⌈X m^3⌉₊*d)
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let n := d^k*full.card
    let W₀ := Fin k × β → JetIndex d J₀
    ∀ [NeZero N] [Nonempty β],
    let H := Fintype.card (JetIndex (fullᶜ).card J × (((P₁ → ZMod N) × W₀) × (Fin slots → Fin N)))
    ∀ {G K : Type} [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (σ₀ : K →ₐ[ℚ] ℂ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)) (hindex : S.index = m)
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (hqmul : ∀ r a c, q r (a*c) = q r a + q r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    (idx : Fin slots ≃ Fin k × β × Fin d)
    (U V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, V a * U a = 1)
    (h : (Fin k → Fin d) → ℂ) (hsampled : sampledBounds (globalFullTransform U h) m a N S)
    (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    (v : ↥(allSelections (Fin k) (β × Fin d)) → (P₁ ⊕ (Fin k → β)) → K)
    (hv : ∀ c j, σ₀ (v c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d))
      (fullDirectionMatrix β h)) c j)
    {B b : ℝ} (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A) (hb : 0 ≤ b) (hb' : b ≤ (m:ℝ)^A)
    (hU : ∀ a i j, ‖U a i j‖ ≤ B) (hV : ∀ a i j, ‖V a i j‖ ≤ B)
    {c₀ : ℕ} (hdv : ∀ i j, (c₀:K)*v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ b)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {bad : ℕ} (hbad : (bad:ℝ) ≤ C*(R^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft : ∀ r w, ∃ L' E' : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (left r w).map σ₀.toRingHom = frequencyIdeal σ₀.toRingHom χ q hq (fun a => U a.1) J₀ r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T))),
    let S' := S.map (targetEquiv N (Equiv.refl (Fin k → Fin d))).toAddMonoidHom
    let P := allowedLabels β (S' : Set ((Fin k → Fin d) → ZMod N))
    let T₁ := RetainedBox full m J
    let right := jetRight χ q full J J₀ v ζ P m
    let single := singleLetters T₁ (Subtype P) left right
    ∀ (den : Ideal (𝓞 K)) (hne : den ≠ ⊥)
    (hlog : normalizedLogNorm den ≤ (m:ℝ)*R^u*Real.log 2)
    (hden : ∀ a i j, IdealClears den (single a i j))
    (hsize : ∀ a (τ : K →+* ℂ) i j, ‖τ (single a i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let I := Subtype P × ((T₁ × (Fin k × β → G)) × W₀)
    let scale := (m:ℝ)*(D i₀)^(2*exponent d k)
    let radius := smoothR m
    let sz := ⌊scale*radius^cGrid⌋₊+1
    ∀ (Vars : Type) [Fintype Vars] [DecidableEq Vars] (d₁ : ℕ)
    (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (M i₀:ℝ)^e₁)
    (hcard : Fintype.card Vars = vcount)
    (fw : Q484.Local.complexBallApproximation K)
    (places : Finset (Ideal (𝓞 K)))
    (hnePlaces : places.Nonempty) (hs : ∀ v ∈ places, v.IsMaximal)
    (Kv : ↥places → Type) [∀ v, NormedField (Kv v)]
    (embed : ∀ v, K →+* Kv v) (hdense : ∀ v, DenseRange (embed v))
    [∀ v, IsUltrametricDist (Kv v)]
    (prime : ↥places → HeightOneSpectrum (𝓞 K)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation K x ≤ 1)
    (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : K)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 K, ‖embed v (algebraMap (𝓞 K) K z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 K, z ∉ v.val → ‖embed v (algebraMap (𝓞 K) K z)‖ = 1)
    (w : ℝ) (hw₀ : (D i₀:ℝ)^(-exponent d k) ≤ w)
    (hweight₀ : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ K : ℝ))
    (reps : Ideal (𝓞 K) → (Vars → Fin sz) → Finset (K →ₐ[ℚ] ℂ))
    (hsep : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i)
    (hweight : ∀ v ∈ places, ∀ i, radius ^ (-ηWeight) * (Module.finrank ℚ K : ℝ) ≤
      2 * ((reps v i).card : ℝ))
    (replacement : Ideal (𝓞 K) → SingleAlphabet (Fin k × β) d m → Matrix I I (MvPolynomial Vars K))
    (grid : Ideal (𝓞 K) → Vars → Fin sz → ℤ)
    (hinj : ∀ v ∈ places, ∀ a, Function.Injective (grid v a))
    (hdegree : (d₁:ℝ) ≤ scale * radius^b₀)
    (degree : ∀ v ∈ places, ∀ a i j, (replacement v a i j).totalDegree ≤ d₁)
    (point : ∀ v, Vars → Kv v)
    (hZ : ∀ v l a b, ‖embed v (single l a b)‖ ≤ (2:ℝ)^((m:ℝ)*radius^(z+1)))
    (he : ∀ v l a b, ‖embed v (single l a b) -
      MvPolynomial.eval (point v) (MvPolynomial.map (embed v) (replacement v.val l a b))‖ ≤
      (2:ℝ)^(-30*scale))
    (sampleSize : ∀ v ∈ places, ∀ i : Vars → Fin sz,
      let letters₁ := fun a => (replacement v a).map (MvPolynomial.eval (fun b => (grid v b (i b) : K)))
      ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ normalizedLogNorm J ≤ (scale*radius^z)*Real.log 2 ∧
        (∀ l a b, IdealClears J (letters₁ l a b)) ∧
        ∀ (φ : K →ₐ[ℚ] ℂ) l a b, ‖φ (letters₁ l a b)‖ ≤ (2:ℝ)^(scale*radius^z))
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
    (node : ∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[ℚ] ℂ), φ ∈ reps v i →
      ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (M i₀^k)))ˣ)
        (U : Fin k → Matrix (Fin d) (Fin d) ℂ),
        let y := weightedSampleDirection φ tensor (fun a => grid v a (i a)) U
        let Z₁ := fun a => (replacement v a).map
          (MvPolynomial.eval (fun b => (grid v b (i b) : K)))
        LocalizedLetters (D i₀) E₀ (some accuracy) power K₀ C₀ S' g y
          φ.toRingHom I Z₁ H n N s ∧
        test (relabelGroup g S) y), False


theorem rawGridByTest {L : Type} [Field L] [NumberField L]
    (imag : L) (himag : imag^2 = -1)
    {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    {p : ℕ} [Fact p.Prime] {e₁ power : ℕ} {E₀ z K₀ C₀ ηWeight accuracy : ℝ}
    (a : ℕ) (u T A C : ℝ) (hT : 49 ≤ T) (hu : 1 ≤ u) (huz : u+2 ≤ z)
    (hz : 41 ≤ z) {vcount : ℕ} {b₀ cGrid : ℝ} :
    ∀ᶠ i in atTop,
    ∀ (test : AddSubgroup ((Fin k → Fin d) → ZMod (M i ^ k)) → ((Fin k → Fin d) → ℂ) → Prop),
    ConditionedGrid L imag M D k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy vcount b₀ cGrid a u 46 1 T i test →
    RawGrid L imag M D k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy vcount b₀ cGrid a u T A C i test := by
  have scale := floor_scale hm hd hr hl
  have hk' : 0 < k := by omega
  filter_upwards [installDimension scale hk hdim, principalInstallBudget scale hk hdim C,
    principalNorm scale hk' d A, principalBig scale k d] with i dims bud norms big test est
  unfold RawGrid
  intro m N s β R J₀ J slots P₁ full n W₀ nz nb H G K _ _ _ _ _ _ _
    σ₀ S hindex q hq χ hχ hqmul hχmul idx U V hDM h hsampled ζ hζ hroot
    v hv B b hB hB' hb hb' hU hV c₀ hdv hall left bad hbad hleft S' P T₁ right single
    den hne hlog hden hsize I scale' radius sz Vars _ _ d₁ hfield hvars fw places hnePlaces
    hs₁ Kv _ embed hdense _ prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    reps hsep hweight replacement grid hinj hdegree degree point hZ he sampleSize tensor node
  obtain ⟨hH,hn,hcard,hwidth,hmult,⟨row⟩,⟨col⟩,⟨coord⟩,hpos,hdimeq⟩ := dims S q hindex hq
  obtain ⟨hx,hc',hn',hedge,hregs,hm',hmax,h45,h46⟩ := bud
  obtain ⟨hH',hz₁,hJ,hr',hshift,hshiftExp,hcost,hmask,hcost'⟩ := norms hB hB' hb hb'
  let f := Equiv.refl (Fin k → Fin d)
  let orb := orbitEquiv full m J (Multiplicative S)
  let active : Fin (n*s) × Bool → Fin n := gridActive
  let pick := fun t => targetGridKey f coord (active t)
  let W := (P₁ → ZMod N) × (W₀ × (Fin (slots-k) → Fin N))
  let rows := multiJointRows T₁ (Fin k × β) G d J₀
  let e := ((Equiv.refl (Subtype P)).prodCongr rows).trans
    (globalPassiveRow (targetGridLabels f S β) orb row)
  let Z := rawLetters T₁ (Subtype P) idx pick left right
  let ε := (2:ℝ)^(-((m:ℝ)*R^T))
  let Z₀ := (2:ℝ)^((m:ℝ)*R^45)
  let regs := Fintype.card (Fin k × β)
  let δ := (regs:ℝ)*ε*(Z₀+ε)^(regs-1)
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hZ₀ : 0 ≤ Z₀ := zero_le_one.trans hz₁
  have hδ : 0 ≤ δ := by unfold δ; positivity
  obtain ⟨⟨huv,hvu⟩,hP,⟨r,hrank,hsplit⟩,hexpand⟩ :=
    principalInstall U h f S coord idx σ₀.toRingHom hdim m J J₀ v hv ζ hζ q hq χ hχ V hDM
      hB hU hV hH' hr' hJ orb row col hb hdv hall hroot hn hx hc' hbad hn' hk' hedge hZ₀ hε
      (le_refl δ) hqmul hχmul hδ big hz₁ hcost hmask active left hleft
      (fun t w hw => principalShiftNorm σ₀.toRingHom J₀ χ q hq (fun a => U a.1) idx
        (activeEmbedding idx (pick t)) w hw (fun a => hU a.1) hB hH' hshift hshiftExp)
  have hdim' := hmax _ hcard
  rw [← hdimeq] at hdim'
  have upper := (hcost' _ (Nat.cast_nonneg _) hdim').trans_eq h46
  refine est W S coord (globalFullTransform U h) hsampled col e (targetGridEmbedding f coord)
    (fun _ => globalBothRest U h S) (fun t => uniformGridOffset f coord idx (active t) J₀)
    _ _ huv hvu σ₀ r regs Z₀ _ hZ₀ (hz₁.trans (le_max_left _ _)) hregs h45 upper
    Z Prod.mk hH hcard hwidth den hne hlog single (rawExpansion idx pick) hden hsize hexpand
    hmult hpos hrank hP hsplit Vars d₁ hfield hvars fw places hnePlaces hs₁ Kv embed hdense prime hprime
    compat hn0 hover hnorm hint hunit w hw₀ hweight₀ reps hsep hweight replacement grid hinj
    hdegree degree point hZ he sampleSize tensor ?_
  intro v hv i₁ φ hφ
  obtain ⟨g,U',localize,htest⟩ := node v hv i₁ φ hφ
  refine ⟨g,U',?_,htest⟩
  let y := weightedSampleDirection φ tensor (fun a => grid v a (i₁ a)) U'
  let Z₁ := fun a => (replacement v a).map (MvPolynomial.eval (fun b => (grid v b (i₁ b) : K)))
  exact Eq.mp (congrArg (fun Q => LocalizedLetters (D i) E₀ (some accuracy) power K₀ C₀ Q g
    y φ.toRingHom I Z₁ H n N s) (principalRowMap S)) localize

theorem rawGridComparison (B : Type) [Field B] [NumberField B]
    (imag : B) (himag : imag^2 = -1) {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (z ηWeight : ℝ) (hz : 41 ≤ z) (hηWeight : 0 ≤ ηWeight)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (a : ℕ) (u T A C : ℝ) (hT : 49 ≤ T) (hu : 1 ≤ u) (huz : u+2 ≤ z) :
    ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (power : ℕ) (η₀ E₀ c K₀ C₀ : ℝ),
    0 < η₀ → 2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c →
    10*c ≤ z → 0 ≤ C₀ →
    ∀ (vcount : ℕ) (b₀ cGrid : ℝ), b₀+2 ≤ cGrid → ∃ t : ℝ, 0 < t ∧ ∀ {b : ℕ → ℝ}, (∀ᶠ i in atTop, 1 ≤ b i) →
    (fun i => Real.log (b i)) =o[atTop] (fun i => Real.log (D i)) →
    ∀ᶠ j in atTop,
    RawGrid B imag M D k d p e power E₀ z K₀ C₀ ηWeight accuracy vcount b₀ cGrid a u T A C j
      (fun S y => Close S (D j) η₀ ((2:ℝ)^(-(((M j:ℝ)*D j^(2*exponent d k))*smoothR (M j)^t))) y) ∧
    RawGrid B imag M D k d p e power E₀ z K₀ C₀ ηWeight accuracy vcount b₀ cGrid a u T A C j
      (fun S y => Four S (D j) (b j) (M j) y) := by
  obtain ⟨accuracy,hpos,run⟩ := conditionedGridComparison B imag himag hm hd hr hl hk hdim p e
    z ηWeight hz hηWeight targets data ext flux seed a u 46 1 T (by norm_num; exact hT) hu huz
  refine ⟨accuracy,hpos,?_⟩
  intro power η₀ E₀ c K₀ C₀ hη₀ hE₀ hc hzc hC₀ vcount b₀ cGrid hbc
  obtain ⟨t,ht,run'⟩ := run power η₀ E₀ c K₀ C₀ hη₀ hE₀ hc hzc hC₀ vcount b₀ cGrid hbc
  refine ⟨t,ht,?_⟩
  intro b hb hlog
  have bridge := rawGridByTest imag himag hm hd hr hl hk hdim
    (p := p) (e₁ := e) (power := power) (E₀ := E₀) (K₀ := K₀) (C₀ := C₀)
    (ηWeight := ηWeight) (accuracy := accuracy) a u T A C hT hu huz hz (vcount := vcount) (b₀ := b₀) (cGrid := cGrid)
  filter_upwards [run' hb hlog, bridge] with j ex use₁
  constructor
  · exact use₁ (fun S y => Close S (D j) η₀ ((2:ℝ)^(-(((M j:ℝ)*D j^(2*exponent d k))*smoothR (M j)^t))) y) ex.1
  · exact use₁ (fun S y => Four S (D j) (b j) (M j) y) ex.2

#print axioms rawGridComparison
end Q484.CompareFull





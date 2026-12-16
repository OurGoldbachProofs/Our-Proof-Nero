import Q484.CompareFull.ExpandDigits
import Q484.CompareFull.Four
import Q484.CompareFull.PrincipalAssembly
import Q484.CompareFull.Initial
import Q484.CompareFull.Height
import Q484.CompareFull.Wave
import Q484.CompareFull.Localized
import Q484.CompareFull.PrincipalNumerics
import Q484.CompareFull.Galois
import Q484.CompareFull.Physical
import Q484.OnePlaceFull.SingleSize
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
set_option maxRecDepth 16384


open NumberField
theorem expandedOrbit {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    (e₁ : ℕ) (z : ℝ)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (power : ℕ) (E c K₀ C₀ : ℝ)
    {bound : ℕ → ℝ} (hb : ∀ᶠ i in atTop, 1 ≤ bound i)
    (hlog : (fun i => Real.log (bound i)) =o[atTop] (fun i => Real.log (D i))) (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hc : ((2*(k+65):ℕ):ℝ) ≤ c) (hzc : 10*c ≤ z) (hC₀ : 0 ≤ C₀)
    :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let s := gridS k m
    let x := gridY m
    ∀ {H n J : ℕ} [NeZero N] {σ Λ F K I κ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] (W : Type) [Fintype W] [DecidableEq W]
    [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    [Fintype F] [DecidableEq F] [Field K] [NumberField K]
    (full : Finset σ) (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (e : I ≃ Fin H × (↥full → Fin m × Λ))
    (key : Fin n ↪ (Fin k → κ))
    (v : ↥full → Λ → Fin n → ZMod N) (H₀ : ↥full → Fin n → ℂ)
    (rest : Fin (n*s) × Bool → W → (Fin k → κ) → (↥full → Λ) → ℂ × (σ → ℂ))
    (b : Fin (n*s) × Bool → W → Fin k → κ → ℂ)
    (f : (Fin n → Fin N) ↪ F)
    (A : Matrix (↥full → Fin m × Λ) F ℂ) (D₁ : Matrix F (↥full → Fin m × Λ) ℂ)
    (hda : D₁ * A = 1)
    (hA : ∀ y i, A y (f i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
      characterJet m (∑ p, ((i p).val : ℂ) * H₀ r p) (y r).1)
    (U V : Fin (n*s) × Bool → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, U t * V t = 1) (hvu : ∀ t, V t * U t = 1)
    {L : Type} [Field L] [NumberField L] [Algebra L K] [IsScalarTower ℚ L K] [Fintype (K ≃ₐ[L] K)]
    (σ₀ : K →ₐ[ℚ] ℂ) (imag : L) (himag : imag ^ 2 = -1) (r : ℕ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    {Ξ : Type} (Z : Ξ → Matrix I I K)
    (encode : Fin (n*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    {Wexp budget : ℝ} (ha : ∀ i j, ‖A i j‖ ≤ (2:ℝ)^Wexp)
    (hd : ∀ i j, ‖D₁ i j‖ ≤ (2:ℝ)^Wexp)
    (hW : 0 ≤ Wexp) (hH : 0 < H) (hn : 0 < n)
    (hdim : Fintype.card I ≤ 2^(auxU k m/2)) (hwidth : n*s+1 ≤ auxU k m)
    (den : Ideal (𝓞 K)) (hne : den ≠ ⊥) {size : ℝ} (hs : 0 ≤ size)
    (hden : ∀ t l, boundedLetter m l → ∀ i j, IdealClears den (Z (encode t l) i j))
    (hall : ∀ t l, boundedLetter m l → ∀ (τ : K →+* ℂ) i j, ‖τ (Z (encode t l) i j)‖ ≤ size)
    (hsize : ((Fintype.card I : ℝ) * size + 1)^(k * (3 * 2^k)) ≤ (2:ℝ)^budget)
    (hlog : ((k * (3 * 2^k) : ℕ):ℝ) * normalizedLogNorm den ≤ budget * Real.log 2)
    (hε : (Fintype.card I : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
            (B + δ)^(k * (3 * 2^k)) * δ ≤
            1 / (2:ℝ)^(gridP (auxU k m) ⌊Wexp⌋₊ + auxU k m + 2)),
    let window := fun (t : Fin (n*s) × Bool) (u : ℤ) => |u| ≤ (2 : ℤ)^waveBit t * ⌊x^3/2⌋₊
    let ρ := (Fintype.card I : ℝ) / smoothR m^10

    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m J Λ) W) idx
    let C := fun t => passiveTransport e e₀ (U t)
    let R := fun t => passiveTransport e₀ e (V t)
    let q := fun t : Fin (n*s) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ (rest t)) (b t) (key (gridActive t))
    let P := fun t l => C t * selectionAlphabet N Finset.univ (q t) (spectatorAction W (labelAction full m J)) l * R t
    n = d^k*full.card → m * Fintype.card Λ = N^(d^k) → 0 < Fintype.card I →
    (r:ℝ)/Fintype.card I ≤ (smoothR m^18)⁻¹ →
    (∀ t l, boundedLetter m l → ∀ i j, ‖P t l i j‖ ≤ B) →
    (∀ t l, boundedLetter m l → ∃ L E : Matrix I I ℂ,
      (Z (encode t l)).map σ₀.toRingHom = P t l + L + E ∧ L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ) →
    Wexp ≤ (m:ℝ) * smoothR m ^ (z-1) → budget ≤ (m:ℝ) * smoothR m ^ (z-1) →
    (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (m:ℝ)^e₁ →
    Q484.Local.complexBallApproximation K →
    ∀ {Ω : Type} (single : Ω → Matrix I I K) (expand : Fin (n*s) × Bool → Ξ → List Ω),
    (∀ t l, boundedLetter m l → (expand t (encode t l)).length ≤ k ∧
      Z (encode t l) = ((expand t (encode t l)).map single).prod) →
    ∀ (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
      (g : (K ≃ₐ[L] K) → (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (direction : Fin d → ℂ),
    (∀ γ : K ≃ₐ[L] K, γ ≠ 1 → ∀ l a b,
      ‖orbitEmbedding σ₀ γ (single l a b)‖ ≤ (2:ℝ)^((m:ℝ)*smoothR m^z)) →
    (∀ γ : K ≃ₐ[L] K, γ ≠ 1 →
      LocalizedLetters (D i) E none power K₀ C₀ S (g γ) (fun a => ∏ r, direction (a r))
        (orbitEmbedding σ₀ γ).toRingHom I single H n N s) →
    ((Finset.univ.filter (fun γ : K ≃ₐ[L] K =>
      γ ≠ 1 ∧ Four (relabelGroup (g γ) S) (D i) (bound i) m (fun a => ∏ r, direction (a r)))).card : ℝ) <
        D i ^ (-exponent d k) * (Module.finrank ℚ K : ℝ) := by
  have scale := floor_scale hm hd hr hl
  filter_upwards [orbitFour hm hd hr hl hk hdim e₁ z targets data ext flux seed
    (k * (k * (3 * 2^k))) power E z c K₀ C₀ _ hb hlog hz hE hc hzc hC₀ (initialGrid hm k),
    principalAssembly scale hk d, principalNumerics scale hk (show 0 ≤ z-1 by linarith)] with i est asm nums
  intro m N s H n J nz σ Λ F K I κ _ _ _ _ W _ _ _ _ _ _ _ _ _ _
    full idx e key v H₀ rest b f A D₁ hda hA U V huv hvu L _ _ _ _ _ σ₀ imag himag r B δ hB hδ
    Ξ Z encode Wexp budget ha hd hW hH hn hdim hwidth den hne size hs hden hall hsize hlog hε
    e₀ C R q P heq hm hi hr hP hsplit hWexp hbud hfield fw Ω single expand hexpand S g direction hZ localize
  let x := gridY m
  obtain ⟨digits,hlen,hmem,_,_,hrZ,hrd,hbits,hwave,J',_,hj,u,coeff,corr,out,input,
    _,_,hR,_,_,_,_,_,hv,hc',ho,hi',_,approx,G,hG,hg,hclear,hall'⟩ :=
    asm W full idx e key v H₀ rest b f A D₁ hda hA U V huv hvu σ₀ imag himag r B δ hB hδ
      Z encode ha hd hW hH hn hdim hwidth den hne hs hden hall hsize hlog hε heq hm hi hr hP hsplit
  obtain ⟨hheight,hendpoint,hcorr,hcoeff⟩ := nums hwidth hWexp hbud hj hg hrd hbits
  rw [sub_add_cancel] at hheight hendpoint hcorr hcoeff
  let ops := (fun t => ∑ j ∈ waveIndices x, coeff t j • ((digits t (u t j)).map Z).prod) + corr
  obtain ⟨clear,height,hH'⟩ := heightRead ops out input G hclear hall' hwidth hdim hrd hbits
    (show 0 ≤ (2:ℝ)^budget by positivity) hwave
  let samples := sliceMatrix ops word out input
  let X₁ := fun τ : K →ₐ[ℚ] ℂ => (WithLp.toLp 2 (fun a => τ (readMatrix samples a)) :
    EuclideanSpace ℂ (ReadIndex H n N s))
  let id₁ : EuclideanSpace ℂ (ReadIndex H n N s) := WithLp.toLp 2 (fun a => stationIdentity a.1 a.2)
  refine est L K n H N s hfield fw samples G hG clear _ height hH' hheight σ₀ imag
    (imagNonreal σ₀ imag himag) X₁ (fun _ _ _ => rfl) id₁ (fun _ _ => rfl)
    (approx _ _ (fun _ _ => rfl) (fun _ _ => rfl)) S g direction ?_
  have hword : ∀ t u a, a ∈ digits t u →
      (expand t a).length ≤ k ∧ Z a = ((expand t a).map single).prod := by
    intro t u a ha
    obtain ⟨l,hl,rfl⟩ := hmem t u a ha
    exact hexpand t l hl
  let flat := fun t j => (digits t (u t j)).flatMap (expand t)
  have hflat := (expandDigits Z single digits expand hlen hword u).1
  have eqops := expandDigitsSum Z single digits expand hword u (waveIndices x) coeff corr
  intro γ hγ
  let τ := (orbitEmbedding σ₀ γ).toRingHom
  have station := (localize γ hγ).station (k * (k * (3 * 2^k))) z (gridZ m)⁻¹
  unfold samples ops
  rw [eqops]
  exact station (waveIndices x) coeff flat corr out input
    (waveCard m) (fun t j _ => hflat t j) (fun t j _ => (hv t j τ).trans hcoeff)
    (fun t a b => (hc' t τ a b).trans hcorr) (fun a b => (ho τ a b).trans hendpoint)
    (fun a b => (hi' τ a b).trans hendpoint) (hZ γ hγ)
    (fun t => (Nat.cast_le.mpr (hR t τ)).trans (initialGridRank hrZ))

#print axioms expandedOrbit
end Q484.CompareFull

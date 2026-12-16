import Q484.CompareFull.ExpandedMoving
import Q484.CompareFull.PrincipalCondition
import Q484.CompareFull.PrincipalSize
import Q484.CompareFull.PrincipalError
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
theorem conditionedMoving {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    (e₁ : ℕ) (z : ℝ)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (power : ℕ) (E c K₀ C₀ : ℝ)
    (η : ℝ) (hη : 0 < η) (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hc : ((2*(k+65):ℕ):ℝ) ≤ c) (hzc : 10*c ≤ z) (hC₀ : 0 ≤ C₀)
    (a : ℕ) (u q₀ c₁ T : ℝ) (hT : max q₀ 1 + 3 ≤ T) (hu : 1 ≤ u) (huz : u+2 ≤ z) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let s := gridS k m
    let β := Fin ⌈X m^3⌉₊
    let σ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β)
    let full := collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)
    let n := d^k*full.card
    let κ := Option (β × Fin d)
    let J := ⌈(m:ℝ)*smoothR m^20⌉₊
    ∀ {H : ℕ} [NeZero N] {K I : Type} [Fintype I] [DecidableEq I] (W : Type) [Fintype W] [DecidableEq W]
    [Field K] [NumberField K]
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)) [Fintype S]
    (coord : Fin n ≃ ↥full × (Fin k → Fin d)) (h : (Fin k → Fin d) → ℂ)
    (hsampled : sampledBounds h m a N S)
    (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (e : I ≃ Fin H × (↥full → Fin m × Multiplicative S))
    (key : Fin n ↪ (Fin k → κ))
    (rest : Fin (n*s) × Bool → W → (Fin k → κ) → (↥full → Multiplicative S) → ℂ × (σ → ℂ))
    (b : Fin (n*s) × Bool → W → Fin k → κ → ℂ)
    (U V : Fin (n*s) × Bool → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, U t * V t = 1) (hvu : ∀ t, V t * U t = 1)
    {L : Type} [Field L] [NumberField L] [Algebra L K] [IsScalarTower ℚ L K] [Fintype (K ≃ₐ[L] K)]
    (σ₀ : K →ₐ[ℚ] ℂ) (imag : L) (himag : imag ^ 2 = -1) (r : ℕ) (regs : ℕ)
    (B₀ B : ℝ) (hB₀ : 0 ≤ B₀) (hB : 1 ≤ B)
    (hregs : (regs:ℝ) ≤ (auxU k m:ℝ)^c₁)
    (hB₀' : B₀ ≤ 2^((m:ℝ)*smoothR m^q₀)) (hB' : B ≤ 2^((m:ℝ)*smoothR m^q₀))
    {Ξ : Type} (Z : Ξ → Matrix I I K)
    (encode : Fin (n*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (hH : 0 < H) (hdim : Fintype.card I ≤ 2^(auxU k m/2)) (hwidth : n*s+1 ≤ auxU k m)
    (den : Ideal (𝓞 K)) (hne : den ≠ ⊥)
    (hlog : normalizedLogNorm den ≤ (m:ℝ)*smoothR m^u*Real.log 2)
    {Ω : Type} (single : Ω → Matrix I I K) (expand : Fin (n*s) × Bool → Ξ → List Ω)
    (hden : ∀ a i j, IdealClears den (single a i j))
    (hall : ∀ a (τ : K →+* ℂ) i j, ‖τ (single a i j)‖ ≤ (2:ℝ)^((m:ℝ)*smoothR m^u))
    (hexpand : ∀ t l, boundedLetter m l → (expand t (encode t l)).length ≤ k ∧
      Z (encode t l) = ((expand t (encode t l)).map single).prod),
    let ε := (2:ℝ)^(-((m:ℝ)*smoothR m^T))
    let δ := (regs:ℝ)*ε*(B₀+ε)^(regs-1)
    let H₀ := fun (r : ↥full) (p : Fin n) => if (coord p).1 = r then h (coord p).2 else 0
    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m J (Multiplicative S)) W) idx
    let C := fun t => passiveTransport e e₀ (U t)
    let R := fun t => passiveTransport e₀ e (V t)
    let q := fun t : Fin (n*s) × Bool =>
      coordinatePhase (gridCoefficient full key (globalLabelValue S coord) H₀ (rest t)) (b t) (key (gridActive t))
    let P := fun t l => (C t * selectionAlphabet N Finset.univ (q t) (spectatorAction W (labelAction full m J)) l * R t : Matrix I I ℂ)
    m * Fintype.card (Multiplicative S) = N^(d^k) → 0 < Fintype.card I →
    (r:ℝ)/Fintype.card I ≤ (smoothR m^18)⁻¹ →
    (∀ t l, boundedLetter m l → ∀ i j, ‖P t l i j‖ ≤ B) →
    (∀ t l, boundedLetter m l → ∃ L E : Matrix I I ℂ,
      (Z (encode t l)).map σ₀.toRingHom = P t l + L + E ∧ L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ) →
    (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (m:ℝ)^e₁ →
    Q484.Local.complexBallApproximation K →
    ∀ (g : (K ≃ₐ[L] K) → (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (direction : Fin d → ℂ),
    (∀ γ : K ≃ₐ[L] K, γ ≠ 1 →
      LocalizedLetters (D i) E none power K₀ C₀ S (g γ) (fun a => ∏ r, direction (a r))
        (orbitEmbedding σ₀ γ).toRingHom I single H n N s) →
    ((Finset.univ.filter (fun γ : K ≃ₐ[L] K =>
      γ ≠ 1 ∧ moving (m := M i) S g direction (D i) η γ)).card : ℝ) <
        D i ^ (-exponent d k) * (Module.finrank ℚ K : ℝ) := by
  have scale := floor_scale hm hd hr hl
  have hk' : 0 < k := by omega
  filter_upwards [expandedMoving hm hd hr hl hk hdim e₁ z targets data ext flux seed power E c K₀ C₀
      η hη hz hE hc hzc hC₀, principalCondition scale hk hdim a z (by linarith),
    principalSize scale hk' hu, principalError scale hk' q₀ c₁ hT] with i est cond size err
  intro m N s β σ full n κ J H nz K I _ _ W _ _ _ _ S _ coord h hsampled idx e key rest b
    U V huv hvu L _ _ _ _ _ σ₀ imag himag r regs B₀ B hB₀ hB hregs hB₀' hB' Ξ Z encode
    hH hdim hwidth den hne hlog Ω single expand hden hall hexpand ε δ H₀ e₀ C R q P
    hm' hi hr' hP hsplit hfield fw g direction localize
  obtain ⟨hn,hW,hWcap,f,A,D₁,hda,hA,ha,hd'⟩ := cond coord S h hsampled
  obtain ⟨hδ,hε⟩ := err hdim hregs hB₀ hB₀' hB hB'
  obtain ⟨hsize,hlog'⟩ := size hdim hlog
  obtain ⟨hd₀,hall₀⟩ := principalLetters single expand encode Z hden hall hexpand
  have hR : 1 ≤ smoothR m := Real.one_le_rpow (by norm_num) (sq_nonneg _)
  refine est W full idx e key (globalLabelValue S coord) H₀ rest b f A D₁ hda hA U V huv hvu σ₀
    imag himag r B δ hB hδ Z encode ha hd' hW hH hn hdim hwidth (den^k) (pow_ne_zero _ hne)
    (by positivity) hd₀ hall₀ hsize hlog' hε rfl hm' hi hr' hP hsplit hWcap ?_ hfield fw
    single expand hexpand S g direction ?_ localize
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (Nat.cast_nonneg _)
  · intro γ _ l x y
    exact (hall l (orbitEmbedding σ₀ γ).toRingHom x y).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (Nat.cast_nonneg _)))

#print axioms conditionedMoving
end Q484.CompareFull

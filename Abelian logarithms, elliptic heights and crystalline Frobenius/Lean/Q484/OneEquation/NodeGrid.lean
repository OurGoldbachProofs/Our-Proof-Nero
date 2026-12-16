import Q484.OneEquation.ConsecutiveGrid
import Q484.MixedFull.NodePower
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
open Q484.PositiveSection
open Q484.OneEquation
open scoped Matrix
set_option linter.unusedVariables false
open Q484.Division Q484.Local
open Q484.Mixed
open Q484.ChartPhysical Q484.FourierCut Q484.Arch
def NodeGrid (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (M : ℕ → ℕ) (D : ℕ → ℕ) (k d p e₁ : ℕ) [Fact p.Prime] (E₀ K₀ C₀ accuracy : ℝ)
    (Vars : Type) [Fintype Vars] [DecidableEq Vars]
    (origin : (Fin k → Fin d) → L) (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
    (b₀ cGrid : ℝ) (a : ℕ) (u T A C : ℝ) (i₀ : ℕ)
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L)) (tangent : Matrix (Fin d) (Fin d) ℂ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀^k)))
    {E : Type} [Field E] (ι : L →+* E) (Γ : Vars → E)
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})] : Prop :=
    let m := M i₀
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let slots := k*(⌈X m^3⌉₊*d)
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [NeZero N] [Nonempty β] {K : Type}
    [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (σ₀ : K →ₐ[ℚ] ℂ)
    (hindex : S.index = m)
    (U V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, V a * U a = 1),
    let h₀ := fun i => algebraMap L K (origin i)
    ∀ (hsampled : sampledBounds (globalFullTransform U (fun j => σ₀ (h₀ j))) m a N S)
    (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    {B : ℝ} (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A)
    (hU : ∀ a i j, ‖U a i j‖ ≤ B) (hV : ∀ a i j, ‖V a i j‖ ≤ B)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {bad : ℕ} (hbad : (bad:ℝ) ≤ C*(R^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft : ∀ χ : G → G →* Kˣ, (∀ x y, (χ x y : K) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ r w, ∃ L' E' : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (left r w).map σ₀.toRingHom = frequencyIdeal σ₀.toRingHom (fun _ => χ) divisionQ divisionQ_bijective (fun a => U a.1) J₀ r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T)))
    (hjoint : jointEnvelope (K := K) (fun z => ∃ r w i j, left r w i j = z)
      ((m:ℝ)*R^u*Real.log 2))
    (hsize : ∀ r w (τ : K →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let scale := (m:ℝ)*(D i₀:ℝ)^(2*exponent d k)
    let sz := ⌊scale*R^cGrid⌋₊+1
    let places := primesOverFinset v₀ (𝓞 K)
    let Kv := receiveField K p v₀
    let embed := fun v => algebraMap K (receiveField K p v₀ v)
    ∀ (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (M i₀:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation K)
    (ρ : ∀ v, E →+* Kv v)
    (hcompat : ∀ v x, ρ v (ι x) = embed v (algebraMap L K x))
    (hZ : ∀ v r w a b, ‖embed v (left r w a b)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let I := JetIndex d J₀ × G
    let Ω := (Fin k × β) × BoundedFrequency d m
    let limit := scale*R^(b₀-1)
    let point := fun v x => ρ v (Γ x)
    ∀ (perm : Ideal (𝓞 K) → Equiv.Perm I) (raw : Ω → Matrix I I (MvPolynomial Vars K))
    (Z : Ω → Matrix I I K) (proj trim : Matrix I I K)
    (hproj : ∀ r w, left r w = Z (r,w) * proj)
    (original : ∀ v, Ω → Matrix I I (Kv v)) (deleted : ℕ) (H cost : ℝ)
    (hH : 0 ≤ H) (hlim : H ≤ limit) (hcost : cost ≤ limit)
    (hd : ∀ u i j, (raw u i j).totalDegree ≤ ⌊scale*R^b₀⌋₊)
    (hu : ∀ v u, ((Z u).map (embed v) - original v u).rank ≤ deleted)
    (hnorm : ∀ v u i j, ‖embed v ((Z u * proj) i j)‖ ≤ (2:ℝ)^H)
    (arch : ∀ u (σ : K →+* ℂ) i j d,
      ‖σ (((raw u * trim.map (MvPolynomial.C : K →+* MvPolynomial Vars K) : Matrix I I (MvPolynomial Vars K)) i j).coeff d)‖ ≤ (2:ℝ)^limit),
    let sample := fun (v : ↥places) u => ((waveShear (perm v.val) (raw u)).map
      (MvPolynomial.map (embed v))).map (MvPolynomial.eval (point v))
    let corrected : ↥places × Ω → Matrix I I (MvPolynomial Vars K) := fun s =>
      waveShear (perm s.1.val) (raw s.2) * (waveShear (perm s.1.val) trim).map (MvPolynomial.C : K →+* MvPolynomial Vars K)
    ∀ (ht : ∀ v u i j, ‖(original v u - sample v u) i j‖ ≤ (2:ℝ)^(-40 * scale))
    (hc : ∀ v u i j, ‖(sample v u * (waveShear (perm v.val) trim).map (embed v)) i j‖ ≤ (2:ℝ)^H)
    (hcorrect : jointEnvelope (K := K) (fun z => ∃ s i j d, (corrected s i j).coeff d = z) cost)
    (base extra : ℝ) (hsplit : K₀ = base + extra)
    (ℓ a₀ a₁ : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ R)
    (hn : ℓ * ⌊R⌋₊^40 ≤ N) (ha : (2:ℝ)^30*a₀ ≤ base) (ha₁ : (2:ℝ)^30*a₁ ≤ extra)
    (hb : (deleted + (1-proj).rank + 2*(1-trim).rank)*⌊R⌋₊^31 ≤ a₁ * Fintype.card I)
    (hside : (3 * (ℓ * ⌊R⌋₊^40) : ℕ) ≤ scale*R^C₀)
    (node : ∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[L] ℂ),
      let x := fun a => ((i a).val : ℤ)
      let M := fun _ : Fin k =>
        (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun a => (x a : ℂ))))ᵀ
      let left : Fin k × β → BoundedFrequency d m → Matrix I I K := fun r w => (waveShear (perm v) (raw (r,w))).map (MvPolynomial.eval (fun a => (x a : K)))
      let I₀ := JetIndex d J₀ × (Fin d → Fin N)
      ∃ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
    (∀ (r : Fin k × β) (u : BoundedFrequency d m),
      let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
        (symbolDirections (M r.1)) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ I ℂ) (err : Matrix I I ℂ) (B Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r u).map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox ℓ ⌊smoothR m⌋₊ x ≠ frequencyBox ℓ ⌊smoothR m⌋₊ y → B x y = 0) ∧
      Z.rank * ⌊smoothR m⌋₊^31 ≤ a₀ * Fintype.card I ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(scale*(smoothR m)^(max (E₀+3) accuracy + 4))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(scale*(smoothR m)^C₀))), False

theorem nodes_of_consecutive {M D : ℕ → ℕ}
    {k d : ℕ} {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {Vars : Type} [Fintype Vars] [DecidableEq Vars]
    {origin : (Fin k → Fin d) → L} {tensor : (Fin k → Fin d) → MvPolynomial Vars L}
    {E : Type} [Field E] {ι : L →+* E} {Γ : Vars → E}
    {p : ℕ} [Fact p.Prime] {v₀ : Ideal (𝓞 L)} [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (scale : PaperScale M D) (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
    (tangent : Matrix (Fin d) (Fin d) ℂ) (hD : tangent.det ≠ 0)
    (hdet : ∀ z : Vars → ℂ, (matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) z)).det = 1) :
    ∃ power : ℕ, ∀ cGrid : ℝ, ∀ᶠ j in atTop,
    ∀ {e₁ a : ℕ} {E₀ K₀ C₀ accuracy b₀ u T A C : ℝ}
      {S : AddSubgroup ((Fin k → Fin d) → ZMod (M j^k))},
      ConsecutiveGrid L M D k d p e₁ power E₀ K₀ C₀ accuracy Vars origin tensor b₀ cGrid a u T A C j matrix tangent S ι Γ v₀ →
      NodeGrid L M D k d p e₁ E₀ K₀ C₀ accuracy Vars origin tensor b₀ cGrid a u T A C j matrix tangent S ι Γ v₀ := by
  obtain ⟨power,hpower⟩ := divisionNodePower tensor matrix tangent hD hdet 3
  refine ⟨power, fun cGrid => ?_⟩
  filter_upwards [integerSites scale d k cGrid, scale.m_top.eventually hpower] with j hsites hbound
  intro e₁ a E₀ K₀ C₀ accuracy b₀ u T A C S recv
  unfold NodeGrid
  intro m N β R J₀ slots G nz nb K _ _ _ _
    σ₀ hindex U V hDM h₀ hsampled ζ hζ hroot
    B hB hB' hU hV left bad hbad hleft hjoint hsize P sz places Kv embed hfield fw ρ hcompat hZ
    I Ω limit point perm raw Z proj trim hproj original deleted H cost hH hlim hcost
    hd hu hnorm arch sample corrected ht hc hcorrect base extra hsplit ℓ a₀ a₁ hl hs hn ha ha₁ hb hside node
  refine recv σ₀ hindex U V hDM hsampled ζ hζ hroot hB hB' hU hV left hbad hleft hjoint hsize
    hfield fw ρ hcompat hZ perm raw Z proj trim hproj original deleted H cost hH hlim hcost hd hu
    hnorm arch ht hc hcorrect base extra hsplit ℓ a₀ a₁ hl hs hn ha ha₁ hb hside ?_
  intro v hv i φ x M' left' I₀
  obtain ⟨W,hWM,hh,hM,hW⟩ := hbound x (fun a => hsites.2.2 (i a))
  obtain ⟨g,boxes⟩ := node v hv i φ
  exact ⟨g,W,hWM,hh,hM,hW,boxes⟩

#print axioms nodes_of_consecutive
end Q484.CompareFull

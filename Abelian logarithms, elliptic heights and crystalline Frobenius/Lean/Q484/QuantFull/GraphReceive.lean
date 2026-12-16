import Q484.QuantFull.MovingReceive
import Q484.QuantFull.GraphInteger
import Q484.QuantFull.GraphSamples
import Q484.CompareFull.ReceiveGrid
namespace Q484.QuantTheta
open Q484.Mixed Q484.Local Q484.Division
open Q484.CompareFull Q484.Main
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Matrix Classical NumberField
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
variable {ι L₀ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField L₀] [CharZero L₀] [IsUltrametricDist L₀] {r t : ℕ} {E : ℝ} {x₀ : ι → L₀}

def GraphReceive (seq : QuantitativeInput r t E x₀) (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (M : ℕ → ℕ) (D : ℕ → ℕ) (d p power : ℕ) [Fact p.Prime] (ιe : Fin d ≃ Letter ι) (E₀ z K₀ C₀ accuracy : ℝ)
    (bound : ℕ) (b₀ cGrid : ℝ) (u T C : ℝ) (i₀ : ℕ)
    (K : Type) [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (point : ∀ v, ι → receiveField K p v₀ v)
    (τ : ℂ) (U₀ : Matrix ι ι ℂ) (v₁ : ι → ℂ)
    (g : (K ≃ₐ[L] K) → (Matrix (Fin d) (Fin d) (ZMod (M i₀^(Fintype.card ι * r))))ˣ) : Prop :=
    let k := Fintype.card ι * r
    let m := M i₀
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let slots := k*(⌈X m^3⌉₊*d)
    let U := fun _ : Fin k => ((periodDiagonal τ U₀ * jetMatrix v₁).submatrix ιe ιe)ᵀ
    ∀ [NeZero N] [Nonempty β] {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (σ₀ : K →ₐ[ℚ] ℂ)
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (hqmul : ∀ r a c, q r (a*c) = q r a + q r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    (idx : Fin slots ≃ Fin k × β × Fin d)
    (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {bad : ℕ} (hbad : (bad:ℝ) ≤ C*(R^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft : ∀ r w, ∃ L' E' : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (left r w).map σ₀.toRingHom = frequencyIdeal σ₀.toRingHom χ q hq (fun a => U a.1) J₀ r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T))),
    ∀ (hjoint : jointEnvelope (K := K) (fun z => ∃ r w i j, left r w i j = z)
      ((m:ℝ)*R^u*Real.log 2))
    (hsize : ∀ r w (τ : K →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let scale := (m:ℝ)*(D i₀:ℝ)^((1+seq.θ)*exponent d k)
    let radius := smoothR m
    let sz := ⌊scale*radius^cGrid⌋₊+1
    let places := primesOverFinset v₀ (𝓞 K)
    let embed := fun v => algebraMap K (receiveField K p v₀ v)
    ∀ (poly : Ideal (𝓞 K) → Fin k × β → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial ι K))
    (hpoly : jointEnvelope (K := K) (fun z => ∃ v ∈ places, ∃ r w i j d,
      (poly v r w i j).coeff d = z) (scale*R^b₀*Real.log 2))
    (harch : ∀ v ∈ places, ∀ (τ : K →+* ℂ) r w i j d,
      ‖τ ((poly v r w i j).coeff d)‖ ≤ (2:ℝ)^(scale*R^b₀))
    (grid : Ideal (𝓞 K) → ι → Fin sz → ℤ)
    (hinj : ∀ v ∈ places, ∀ a, Function.Injective (grid v a))
    (hgrid : ∀ v ∈ places, ∀ i j, (grid v i j).natAbs ≤ m^bound)
    (degree : ∀ v ∈ places, ∀ r w i j, (poly v r w i j).totalDegree ≤ ⌊scale*R^b₀⌋₊)
    (hZ : ∀ v r w a b, ‖embed v (left r w a b)‖ ≤ (2:ℝ)^((m:ℝ)*radius^u))
    (he : ∀ v r w a b, ‖embed v (left r w a b) -
      MvPolynomial.eval (point v) (MvPolynomial.map (embed v) (poly v.val r w a b))‖ ≤
      (2:ℝ)^(-30*scale)),
    let tensor := gridJets L seq i₀ ιe
    let tens := fun j => MvPolynomial.map (algebraMap L K) (tensor j)
    let h₁ := fun v (i : ι → Fin sz) j => MvPolynomial.eval (fun a => (grid v a (i a) : K)) (tens j)
    let left₁ := fun v (i : ι → Fin sz) r w =>
      (poly v r w).map (MvPolynomial.eval (fun a => (grid v a (i a) : K)))
    ∀ (node : ∀ v ∈ places, ∀ (i : ι → Fin sz) (φ : K →ₐ[L] ℂ),
      ∃ γ : K ≃ₐ[L] K,
        let w := fun a => grid v a (i a)
        let U := fun _ : Fin k => ((periodDiagonal τ U₀ * jetMatrix (fun a => (w a : ℂ))).submatrix ιe ιe)ᵀ
        let y := sampleDirection tensor (fun a => grid v a (i a)) U
        LocalModel ((D i₀:ℝ)^((1+seq.θ)/2)) E₀ (some accuracy) power K₀ C₀ (g γ) y
          (φ.restrictScalars ℚ).toRingHom q χ (h₁ v i) ζ (left₁ v i)), False


end Q484.QuantTheta



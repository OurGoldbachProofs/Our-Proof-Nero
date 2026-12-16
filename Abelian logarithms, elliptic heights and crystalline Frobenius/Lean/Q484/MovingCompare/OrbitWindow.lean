import Q484.MovingCompare.OrbitStream
import Q484.MovingCompare.OrbitChoices
import Q484.MovingCompare.OrbitRoundLoss
import Q484.MovingCompare.OrbitRealize
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Q484.Readout Q484.Smooth Q484.Compression
open Real NumberField
open scoped NumberField Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K] [IsGalois F K]
    [Fintype (K ≃ₐ[F] K)]

theorem orbit_of_window {event : (K ≃ₐ[F] K) → Prop} {u m degree : ℕ} {W R precision : ℝ}
    {H n l N₀ : ℕ} [NeZero N₀] [Nonempty (sliceData H n N₀ l)]
    {X Λ F₀ : Type} [Fintype X] [DecidableEq X] [Fintype Λ] [DecidableEq Λ]
    [Fintype F₀] [DecidableEq F₀] {d : ℕ} (τ : K →ₐ[ℚ] ℂ)
    (ii : F) (hii : τ (algebraMap F K ii) = Complex.I)
    (e : X ≃ Fin H × Λ) (f : (Fin n → Fin N₀) ↪ F₀)
    (A : Matrix Λ F₀ ℂ) (D : Matrix F₀ Λ ℂ) (bound : ℝ)
    (hda : D * A = 1) (hA : ∀ i j, ‖A i j‖ ≤ bound) (hD : ∀ i j, ‖D i j‖ ≤ bound)
    (x : ℝ) {Ξ : Type} (Z : Ξ → Matrix X X K) (corr : Matrix X X K)
    (digits : Fin (n*l) × Bool → ℤ → List Ξ) (ρ : ℝ) (M P r : ℕ)
    (E : Fin (n*l) × Bool → ℤ → Matrix X X ℂ)
    (hE : ∀ a j, |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e (fullWaveTerm f A D a j) - E a j).rank : ℝ) ≤ ρ)
    (he : ∀ a j, |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ →
      ∀ i k, ‖E a j i k - τ (((digits a j).map (fun b => Z b * corr)).prod i k)‖ ≤ 1 / (2:ℝ)^(P+u+2))
    (hM : (N₀ : ℝ)^n * bound ≤ 2^M)
    (hshift : ∀ a : Fin (n*l) × Bool,
      H * ((8 * (1/x) * N₀ + 4 * (2 : ℝ)^(waveBit a)) * (N₀ : ℝ)^(n-1)) +
        (waveIndices x).card * ρ ≤ r)
    (hrd : r ≤ 2^u) (hd : Fintype.card X ≤ 2^(u/2)) (hu : 1024 ≤ u)
    (hm : u^400 ≤ 2*u+2*M+1) (hP : (2*u+2*M+1)*u^3 ≤ P)
    (hx : 0 ≤ x) (hx' : (u:ℝ)^1203 ≤ x^3) (dataEquiv : Fin d ≃ sliceData H n N₀ l)
    (sizes : WordSize (n := n) (l := l) x (fun b => Z b * corr) digits W ((2:ℝ)^W))
    (hs : 0 < n*l) (hK : Module.finrank ℚ K ≤ m^degree)
    (hdisc : |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^degree)^(Module.finrank ℚ K))
    (hW : (u:ℝ)+2 ≤ W) (hR : 128*(u:ℝ) ≤ R)
    (hprec : 200*(u:ℝ)*(W*R) ≤ precision)
    (hMW : (M:ℝ) ≤ W) (hPW : (P:ℝ) ≤ W)
    (hwave : (waveIndices x).card ≤ 2^u) (height : ℝ) (hle : precision ≤ height)
    (hscale : (u : ℝ)^400*(W*R+height+1) ≤ (2 : ℝ)^u)
    (hlen : ∀ t z, (digits t z).length ≤ u)
    (hlocal : ∀ i : ↥(badSet event), ∃ cap : ℕ,
      ∃ v : OrbitLetters (m := n) (s := l) τ i.val x (fun a => Z a * corr) digits,
      0 ≤ v.U ∧ v.U ≤ 2^(height/3) ∧ 0 ≤ v.V ∧ v.V ≤ 2^(height/3) ∧
      0 ≤ v.matrixSize ∧ v.matrixSize ≤ 2^W ∧ v.digitSize ≤ 2^W ∧
      v.digitError ≤ 2^(-(7/4:ℝ)*precision) ∧
      (∀ t z, ((digits t z).map fun a => (v.error a).rank).sum ≤ cap ∧
        (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card X else 0) +
          ((digits t z).map v.cost).sum ≤ cap) ∧
      LetterVolume (n*l) d u (Fintype.card v.A) (Fintype.card v.I)
        (Fintype.card v.H) (r + (waveIndices x).card * (cap+cap))) :
    Nonempty (OrbitStream event u m degree W R precision) := by
  choose cap v hU₀ hU hV₀ hV hM₀ hmatrix hsize herr hrank volume using hlocal
  refine ⟨{
    H, n, l, N₀, X, Λ, F₀, d, τ, ii, hii, e, f, A, D, bound, hda, hA, hD, x, Ξ,
    Z := fun a => Z a * corr,
    digits := digits,
    δ := 1 / (2:ℝ)^(P+u+2),
    ρ, M, P, r, E, hE, he, hM, hshift, hrd, hd, hu, hm, hP, hx, hx', dataEquiv, sizes,
    hδ := by positivity,
    hs, hK, hdisc, hW, hR, hprec, hMW, hPW,
    hε := le_rfl,
    hwave, cap, v, height, hle, hscale, hU₀, hU, hV₀, hV, hM₀, hmatrix, hsize, herr, hlen,
    hrank, volume }⟩

end
end Q484.MovingCompare
